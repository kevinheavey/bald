import LayoutDefaultNames
import LinkReferenceNamed
import DynMergeRust
import Straight

/-! The output section that collects an input section, from its name alone.
`output_name` looks at one byte first and then at a few names. This is the
first match in one table, and the table agrees with the reference linker. -/
open Aeneas Aeneas.Std Result
namespace OutputNames
open bald_layout_default_names
open LinkReserved (ascii)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def bytes (s : Slice Std.U8) : List Nat := s.val.map UScalar.val

/-- The name alone, or in front of a dot. -/
def dotted (p n : List Nat) : Bool := n == p || (p ++ [46]).isPrefixOf n

inductive Kind where
  | dotted
  | alone
  /-- Anything can follow. -/
  | starts
deriving DecidableEq

def hit : Kind → List Nat → List Nat → Bool
  | .dotted,p,n => dotted p n
  | .alone,p,n => n == p
  | .starts,p,n => p.isPrefixOf n

structure Row where
  kind : Kind
  text : String
  output : Collected

def Row.hits (r : Row) (n : List Nat) : Bool := hit r.kind (ascii r.text) n

/-- The first match counts. -/
def rows : List Row :=
  [⟨.alone,"LARGE_COMMON",.Lbss⟩,
   ⟨.dotted,".text",.Text⟩,⟨.dotted,".tbss",.Tbss⟩,⟨.alone,".tcommon",.Tbss⟩,⟨.dotted,".tdata",.Tdata⟩,
   ⟨.dotted,".data.rel.ro",.DataRelRo⟩,⟨.dotted,".data",.Data⟩,⟨.dotted,".rodata",.Rodata⟩,⟨.dotted,".srodata",.Srodata⟩,
   ⟨.dotted,".bss",.Bss⟩,⟨.dotted,".init_array",.InitArray⟩,⟨.dotted,".fini_array",.FiniArray⟩,
   ⟨.dotted,".gcc_except_table",.GccExceptTable⟩,
   ⟨.dotted,".gnu.linkonce.d.rel.ro",.DataRelRo⟩,⟨.dotted,".gnu.linkonce.t",.Text⟩,⟨.dotted,".gnu.linkonce.td",.Tdata⟩,⟨.dotted,".gnu.linkonce.tb",.Tbss⟩,
   ⟨.dotted,".gnu.linkonce.r",.Rodata⟩,⟨.dotted,".gnu.linkonce.d",.Data⟩,⟨.dotted,".gnu.linkonce.s",.Data⟩,
   ⟨.dotted,".gnu.linkonce.b",.Bss⟩,⟨.dotted,".gnu.linkonce.sb",.Bss⟩,⟨.dotted,".gnu.linkonce.l",.Ldata⟩,
   ⟨.dotted,".gnu.linkonce.lr",.Lrodata⟩,⟨.dotted,".gnu.linkonce.lb",.Lbss⟩,
   ⟨.dotted,".gnu.linkonce.wi",.DebugInfo⟩,⟨.dotted,".gnu.linkonce.armexidx",.ArmExidx⟩,
   ⟨.dotted,".gnu.linkonce.armextab",.ArmExtab⟩,
   ⟨.alone,".preinit_array",.PreinitArray⟩,⟨.starts,".ARM.exidx",.ArmExidx⟩,⟨.starts,".ARM.extab",.ArmExtab⟩,
   ⟨.dotted,".ldata",.Ldata⟩,⟨.dotted,".lrodata",.Lrodata⟩,⟨.dotted,".lbss",.Lbss⟩]

def found (n : List Nat) : Option Collected := (rows.find? (·.hits n)).map (·.output)

/-! ## One byte decides which rows are left -/

private theorem hit_second {k : Kind} {p n : List Nat} (long : 2 ≤ p.length) (h : hit k p n = true) : n[1]? = p[1]? := by
  have pre {q : List Nat} (h : (p ++ q).isPrefixOf n = true) : n[1]? = p[1]? := by
    obtain ⟨t,rfl⟩ := List.isPrefixOf_iff_prefix.mp h
    rw [List.append_assoc,List.getElem?_append_left (by omega)]
  cases k with
  | dotted =>
    simp only [hit,dotted,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | h
    · rfl
    · exact pre h
  | alone => simp only [hit,beq_iff_eq] at h; rw [h]
  | starts => exact pre (q := []) (by simpa [hit] using h)

private theorem long : ∀ r ∈ rows, 2 ≤ (ascii r.text).length := by decide

/-- The rows whose second byte is this one. -/
def left (c : Option Nat) : List Row := rows.filter fun r => (ascii r.text)[1]? == c

private theorem found_left (n : List Nat) : found n = ((left n[1]?).find? (·.hits n)).map (·.output) := by
  unfold found left
  congr 1
  have (rs : List Row) (all : ∀ r ∈ rs, 2 ≤ (ascii r.text).length) :
      rs.find? (·.hits n) = (rs.filter fun r => (ascii r.text)[1]? == n[1]?).find? (·.hits n) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have ih := ih fun r m => all r (List.mem_cons_of_mem _ m)
      by_cases h : r.hits n = true
      · have := hit_second (all r List.mem_cons_self) h
        simp [List.filter_cons,this,h]
      · by_cases s : (ascii r.text)[1]? == n[1]?
        · simp [List.filter_cons,s,h,ih]
        · simp [List.filter_cons,s,h,ih]
  exact this rows long

/-! ## The translated tests -/

private theorem slices (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
    ok (bytes a == bytes b) := core.slice.cmp.PartialEqSlice.eq_u8 a b

theorem prefix_exact (n p : Slice Std.U8) : section_prefix n p = ok (dotted (bytes p) (bytes n)) := by
  unfold section_prefix dotted
  rw [slices,bind_ok]
  by_cases same : bytes n = bytes p
  · simp [same]
  · have no : (bytes n == bytes p) = false := by simpa using same
    simp only [no,Bool.false_eq_true,ite_false,core.slice.Slice.starts_with_u8,bind_ok,Bool.false_or]
    change (if (bytes p).isPrefixOf (bytes n) then _ else _) = _
    have len : (Slice.len p).val = (bytes p).length := by simp [bytes]
    have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) n (Slice.len p) =
        ok n.val[(bytes p).length]? := by
      rw [← len]
      rfl
    split
    · rename_i pre
      obtain ⟨t,rest⟩ := List.isPrefixOf_iff_prefix.mp pre
      have get_ : (bytes n)[(bytes p).length]? = t[0]? := by rw [← rest,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      have map_ : (bytes n)[(bytes p).length]? = n.val[(bytes p).length]?.map UScalar.val := by simp [bytes]
      rw [at_,bind_ok,← rest]
      rw [map_] at get_
      have goal_ : (bytes p ++ [46]).isPrefixOf (bytes p ++ t) = (t[0]? == some 46) := by
        rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,List.prefix_append_right_inj]
        cases t with
        | nil => simp
        | cons x t => simp only [List.cons_prefix_cons,List.nil_prefix,and_true,List.getElem?_cons_zero,beq_iff_eq,Option.some.injEq]; exact eq_comm
      rw [goal_,← get_]
      cases n.val[(bytes p).length]? with
      | none => rfl
      | some x =>
        simp only [core.option.PartialEqOption.eq,Option.map_some]
        change ok (decide (x = 46#u8)) = _
        congr 1
        rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,Option.some.injEq]
        exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    · rename_i pre
      congr 1
      by_contra more
      have : (bytes p ++ [46]).isPrefixOf (bytes n) = true := by
        cases e : (bytes p ++ [46]).isPrefixOf (bytes n) <;> simp_all
      exact pre (List.isPrefixOf_iff_prefix.mpr ((List.prefix_append _ _).trans (List.isPrefixOf_iff_prefix.mp this)))

theorem array_exact (n : Slice Std.U8) {k : Std.Usize} (a : Array Std.U8 k) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a = ok (bytes n == a.val.map UScalar.val) := by
  unfold core.array.equality.SliceArray.eq bytes
  generalize n.val = xs
  generalize a.val = ys
  split
  · rename_i h
    induction xs generalizing ys with
    | nil =>
      obtain rfl : ys = [] := List.length_eq_zero_iff.mp h.symm
      rfl
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have rest := ih ys (by simpa using h)
        rw [List.zip_cons_cons,List.allM]
        have one : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl
        simp only [one,bind_tc_ok]
        change (match decide (x = y) with
          | true => List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys)
          | false => ok false) = _
        by_cases e : x = y
        · subst e
          simp only [decide_true]
          refine Eq.trans rest ?_
          congr 1
          rw [Bool.eq_iff_iff]
          simp
        · have : ¬x.val = y.val := fun v => e (UScalar.eq_of_val_eq v)
          have no : (x.val == y.val) = false := by simpa using this
          simp only [e,decide_false,List.map_cons,List.cons_beq_cons,no,Bool.false_and]
  · rename_i h
    congr 1
    symm
    rw [beq_eq_false_iff_ne]
    intro e
    exact h (by simpa using congrArg List.length e)

private theorem w0 : ascii "LARGE_COMMON" = [76,65,82,71,69,95,67,79,77,77,79,78] := by decide
private theorem w1 : ascii ".text" = [46,116,101,120,116] := by decide
private theorem w2 : ascii ".tbss" = [46,116,98,115,115] := by decide
private theorem w3 : ascii ".tcommon" = [46,116,99,111,109,109,111,110] := by decide
private theorem w4 : ascii ".tdata" = [46,116,100,97,116,97] := by decide
private theorem w5 : ascii ".data.rel.ro" = [46,100,97,116,97,46,114,101,108,46,114,111] := by decide
private theorem w6 : ascii ".data" = [46,100,97,116,97] := by decide
private theorem w7 : ascii ".rodata" = [46,114,111,100,97,116,97] := by decide
private theorem w8 : ascii ".srodata" = [46,115,114,111,100,97,116,97] := by decide
private theorem w9 : ascii ".bss" = [46,98,115,115] := by decide
private theorem w10 : ascii ".init_array" = [46,105,110,105,116,95,97,114,114,97,121] := by decide
private theorem w11 : ascii ".fini_array" = [46,102,105,110,105,95,97,114,114,97,121] := by decide
private theorem w12 : ascii ".gcc_except_table" = [46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101] := by decide
private theorem w13 : ascii ".gnu.linkonce.d.rel.ro" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,100,46,114,101,108,46,114,111] := by decide
private theorem w14 : ascii ".gnu.linkonce.t" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,116] := by decide
private theorem w15 : ascii ".gnu.linkonce.r" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,114] := by decide
private theorem w16 : ascii ".gnu.linkonce.d" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,100] := by decide
private theorem w17 : ascii ".gnu.linkonce.s" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,115] := by decide
private theorem w18 : ascii ".gnu.linkonce.b" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,98] := by decide
private theorem w19 : ascii ".gnu.linkonce.l" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,108] := by decide
private theorem w20 : ascii ".gnu.linkonce.td" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,116,100] := by decide
private theorem w21 : ascii ".gnu.linkonce.tb" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,116,98] := by decide
private theorem w22 : ascii ".gnu.linkonce.sb" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,115,98] := by decide
private theorem w23 : ascii ".gnu.linkonce.lr" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,108,114] := by decide
private theorem w24 : ascii ".gnu.linkonce.lb" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,108,98] := by decide
private theorem w25 : ascii ".gnu.linkonce.wi" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,119,105] := by decide
private theorem w26 : ascii ".gnu.linkonce.armexidx" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,97,114,109,101,120,105,100,120] := by decide
private theorem w27 : ascii ".gnu.linkonce.armextab" = [46,103,110,117,46,108,105,110,107,111,110,99,101,46,97,114,109,101,120,116,97,98] := by decide
private theorem w28 : ascii ".preinit_array" = [46,112,114,101,105,110,105,116,95,97,114,114,97,121] := by decide
private theorem w29 : ascii ".ARM.exidx" = [46,65,82,77,46,101,120,105,100,120] := by decide
private theorem w30 : ascii ".ARM.extab" = [46,65,82,77,46,101,120,116,97,98] := by decide
private theorem w31 : ascii ".ldata" = [46,108,100,97,116,97] := by decide
private theorem w32 : ascii ".lrodata" = [46,108,114,111,100,97,116,97] := by decide
private theorem w33 : ascii ".lbss" = [46,108,98,115,115] := by decide

private theorem lit {k : Std.Usize} (xs : List Std.U8) (h) : bytes (Array.to_slice (Array.make k xs h)) = xs.map UScalar.val := by
  simp [bytes]

private theorem out_text : bytes (Array.to_slice OUTPUT.text) = [46,116,101,120,116] := by simp [OUTPUT,bytes]
private theorem out_rodata : bytes (Array.to_slice OUTPUT.rodata) = [46,114,111,100,97,116,97] := by simp [OUTPUT,bytes]
private theorem out_data : bytes (Array.to_slice OUTPUT.data) = [46,100,97,116,97] := by simp [OUTPUT,bytes]
private theorem out_bss : bytes (Array.to_slice OUTPUT.bss) = [46,98,115,115] := by simp [OUTPUT,bytes]
private theorem out_tdata : bytes (Array.to_slice OUTPUT.tdata) = [46,116,100,97,116,97] := by simp [OUTPUT,bytes]
private theorem out_tbss : bytes (Array.to_slice OUTPUT.tbss) = [46,116,98,115,115] := by simp [OUTPUT,bytes]
private theorem out_data_rel_ro : bytes (Array.to_slice OUTPUT.data_rel_ro) = [46,100,97,116,97,46,114,101,108,46,114,111] := by simp [OUTPUT,bytes]
private theorem out_gcc_except_table : bytes (Array.to_slice OUTPUT.gcc_except_table) = [46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101] := by simp [OUTPUT,bytes]

private theorem starts (n p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 n p =
    ok ((bytes p).isPrefixOf (bytes n)) := core.slice.Slice.starts_with_u8 n p

private theorem second (n : Slice Std.U8) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) n 1#usize =
    ok n.val[1]? := rfl

private theorem no_row {c : Nat} (no : c ∉ [65,98,100,102,103,105,108,112,114,115,116]) : left (some c) = [] := by
  refine List.filter_eq_nil_iff.mpr fun r m => ?_
  have all : ∀ r ∈ rows, ∃ c ∈ [65,98,100,102,103,105,108,112,114,115,116], (ascii r.text)[1]? = some c := by decide
  obtain ⟨d,md,e⟩ := all r m
  rw [e]
  intro h
  simp only [beq_iff_eq,Option.some.injEq] at h
  exact no (h ▸ md)

/-! ## `.gnu.linkonce.` and a kind -/

def linkRows : List Row := [⟨.dotted,".gnu.linkonce.d.rel.ro",.DataRelRo⟩,
   ⟨.dotted,".gnu.linkonce.t",.Text⟩,⟨.dotted,".gnu.linkonce.td",.Tdata⟩,⟨.dotted,".gnu.linkonce.tb",.Tbss⟩,
   ⟨.dotted,".gnu.linkonce.r",.Rodata⟩,⟨.dotted,".gnu.linkonce.d",.Data⟩,⟨.dotted,".gnu.linkonce.s",.Data⟩,
   ⟨.dotted,".gnu.linkonce.b",.Bss⟩,⟨.dotted,".gnu.linkonce.sb",.Bss⟩,⟨.dotted,".gnu.linkonce.l",.Ldata⟩,
   ⟨.dotted,".gnu.linkonce.lr",.Lrodata⟩,⟨.dotted,".gnu.linkonce.lb",.Lbss⟩,⟨.dotted,".gnu.linkonce.wi",.DebugInfo⟩,
   ⟨.dotted,".gnu.linkonce.armexidx",.ArmExidx⟩,⟨.dotted,".gnu.linkonce.armextab",.ArmExtab⟩]

private def kinds : List (List Nat × Collected) := [([116],.Text),([116,100],.Tdata),([116,98],.Tbss),([114],.Rodata),([100],.Data),([115],.Data),
   ([98],.Bss),([115,98],.Bss),([108],.Ldata),([108,114],.Lrodata),([108,98],.Lbss),([119,105],.DebugInfo),
   ([97,114,109,101,120,105,100,120],.ArmExidx),([97,114,109,101,120,116,97,98],.ArmExtab)]

set_option maxHeartbeats 1000000 in
private theorem kind_exact (s1 : Slice Std.U8) : (do
    if (Slice.len s1) = 1#usize
    then
      let i1 ← Slice.index_usize s1 0#usize
      match i1 with
      | 116#uscalar => ok (some Collected.Text)
      | 114#uscalar => ok (some Collected.Rodata)
      | 100#uscalar => ok (some Collected.Data)
      | 115#uscalar => ok (some Collected.Data)
      | 98#uscalar => ok (some Collected.Bss)
      | 108#uscalar => ok (some Collected.Ldata)
      | _ => ok none
    else
      if (Slice.len s1) = 2#usize
      then
        let i1 ← Slice.index_usize s1 0#usize
        match i1 with
        | 116#uscalar =>
          let i2 ← Slice.index_usize s1 1#usize
          match i2 with
          | 100#uscalar => ok (some Collected.Tdata)
          | 98#uscalar => ok (some Collected.Tbss)
          | _ => ok none
        | 115#uscalar =>
          let i2 ← Slice.index_usize s1 1#usize
          match i2 with
          | 98#uscalar => ok (some Collected.Bss)
          | _ => ok none
        | 108#uscalar =>
          let i2 ← Slice.index_usize s1 1#usize
          match i2 with
          | 114#uscalar => ok (some Collected.Lrodata)
          | 98#uscalar => ok (some Collected.Lbss)
          | _ => ok none
        | 119#uscalar =>
          let i2 ← Slice.index_usize s1 1#usize
          match i2 with
          | 105#uscalar => ok (some Collected.DebugInfo)
          | _ => ok none
        | _ => ok none
      else
        if (Slice.len s1) = 8#usize
        then
          let s2 ←
            lift (Array.to_slice
              (Array.make 8#usize [
                97#u8, 114#u8, 109#u8, 101#u8, 120#u8, 105#u8, 100#u8, 120#u8
                ]))
          let i1 ← core.intrinsics.slice_prefix_mismatch s1 s2 8#usize
          match i1 with
          | 0#iscalar => ok (some Collected.ArmExidx)
          | _ =>
            let s3 ←
              lift (Array.to_slice
                (Array.make 8#usize [
                  97#u8, 114#u8, 109#u8, 101#u8, 120#u8, 116#u8, 97#u8, 98#u8
                  ]))
            let i2 ← core.intrinsics.slice_prefix_mismatch s1 s3 8#usize
            match i2 with
            | 0#iscalar => ok (some Collected.ArmExtab)
            | _ => ok none
        else ok none) = ok ((kinds.find? fun k => bytes s1 == k.1).map (·.2)) := by
  obtain ⟨xs,xe⟩ : ∃ xs, s1.val = xs := ⟨_,rfl⟩
  have len : (Slice.len s1).val = xs.length := by simp [xe]
  have at_ (i : Std.Usize) (x : Std.U8) (h : xs[i.val]? = some x) : Slice.index_usize s1 i = ok x := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨y,run,v⟩ := Straight.result (Slice.index_usize_spec s1 i (by change i.val < s1.val.length; rw [xe]; exact lt))
    rw [run,v]
    simp [xe,is]
  have size (m : Std.Usize) : (Slice.len s1 = m) ↔ xs.length = m.val := by
    rw [← len]
    exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
  have cmp (p : Slice Std.U8) (h : p.val.length = 8) (h' : xs.length = 8) :
      core.intrinsics.slice_prefix_mismatch s1 p 8#usize = ok (if bytes s1 == bytes p then 0#i32 else 1#i32) := by
    unfold core.intrinsics.slice_prefix_mismatch
    rw [ite_eq_left ⟨by change 8 ≤ s1.val.length; rw [xe]; omega,by change 8 ≤ p.val.length; omega⟩]
    rw [show (8#usize).val = 8 from rfl,List.take_of_length_le (by rw [xe]; omega),List.take_of_length_le (by omega)]
    congr 1
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [beq_iff_eq]
    exact ⟨fun h => by unfold bytes; rw [h],fun h => List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h⟩
  simp only [size]
  have be : bytes s1 = xs.map UScalar.val := by unfold bytes; rw [xe]
  rw [be]
  match xs with
  | [] => rfl
  | [a] =>
    simp only [List.length_singleton,show (1#usize).val = 1 from rfl,ite_true,at_ 0#usize a rfl,bind_ok]
    by_cases a116 : a = 116#u8
    · subst a116
      rfl
    by_cases a114 : a = 114#u8
    · subst a114
      rfl
    by_cases a100 : a = 100#u8
    · subst a100
      rfl
    by_cases a115 : a = 115#u8
    · subst a115
      rfl
    by_cases a98 : a = 98#u8
    · subst a98
      rfl
    by_cases a108 : a = 108#u8
    · subst a108
      rfl
    have na116 : (a.val == 116) = false := by simpa using fun h => a116 (UScalar.eq_of_val_eq h)
    have na114 : (a.val == 114) = false := by simpa using fun h => a114 (UScalar.eq_of_val_eq h)
    have na100 : (a.val == 100) = false := by simpa using fun h => a100 (UScalar.eq_of_val_eq h)
    have na115 : (a.val == 115) = false := by simpa using fun h => a115 (UScalar.eq_of_val_eq h)
    have na98 : (a.val == 98) = false := by simpa using fun h => a98 (UScalar.eq_of_val_eq h)
    have na108 : (a.val == 108) = false := by simpa using fun h => a108 (UScalar.eq_of_val_eq h)
    split
    all_goals first | (exact absurd rfl ‹_›) | simp [kinds,na116,na114,na100,na115,na98,na108]
  | [a,b] =>
    simp only [List.length_cons,List.length_nil,show (1#usize).val = 1 from rfl,show (2#usize).val = 2 from rfl,
      show ¬(0 + 1 + 1 = 1) by decide,ite_false,show 0 + 1 + 1 = 2 from rfl,ite_true,at_ 0#usize a rfl,at_ 1#usize b rfl,bind_ok]
    by_cases a116 : a = 116#u8
    · subst a116
      clear cmp at_ size len
      by_cases b100 : b = 100#u8
      · subst b100
        rfl
      by_cases b98 : b = 98#u8
      · subst b98
        rfl
      have nb100 : (b.val == 100) = false := by simpa using fun h => b100 (UScalar.eq_of_val_eq h)
      have nb98 : (b.val == 98) = false := by simpa using fun h => b98 (UScalar.eq_of_val_eq h)
      split <;> first
        | (rename_i h; exact absurd h (by decide))
        | (split <;> first | (exact absurd rfl ‹_›) | simp [kinds,nb100,nb98])
        | simp [kinds,nb100,nb98]
    by_cases a115 : a = 115#u8
    · subst a115
      clear cmp at_ size len
      by_cases b98 : b = 98#u8
      · subst b98
        rfl
      have nb98 : (b.val == 98) = false := by simpa using fun h => b98 (UScalar.eq_of_val_eq h)
      split <;> first
        | (rename_i h; exact absurd h (by decide))
        | (split <;> first | (exact absurd rfl ‹_›) | simp [kinds,nb98])
        | simp [kinds,nb98]
    by_cases a108 : a = 108#u8
    · subst a108
      clear cmp at_ size len
      by_cases b114 : b = 114#u8
      · subst b114
        rfl
      by_cases b98 : b = 98#u8
      · subst b98
        rfl
      have nb114 : (b.val == 114) = false := by simpa using fun h => b114 (UScalar.eq_of_val_eq h)
      have nb98 : (b.val == 98) = false := by simpa using fun h => b98 (UScalar.eq_of_val_eq h)
      split <;> first
        | (rename_i h; exact absurd h (by decide))
        | (split <;> first | (exact absurd rfl ‹_›) | simp [kinds,nb114,nb98])
        | simp [kinds,nb114,nb98]
    by_cases a119 : a = 119#u8
    · subst a119
      clear cmp at_ size len
      by_cases b105 : b = 105#u8
      · subst b105
        rfl
      have nb105 : (b.val == 105) = false := by simpa using fun h => b105 (UScalar.eq_of_val_eq h)
      split <;> first
        | (rename_i h; exact absurd h (by decide))
        | (split <;> first | (exact absurd rfl ‹_›) | simp [kinds,nb105])
        | simp [kinds,nb105]
    have na116 : (a.val == 116) = false := by simpa using fun h => a116 (UScalar.eq_of_val_eq h)
    have na115 : (a.val == 115) = false := by simpa using fun h => a115 (UScalar.eq_of_val_eq h)
    have na108 : (a.val == 108) = false := by simpa using fun h => a108 (UScalar.eq_of_val_eq h)
    have na119 : (a.val == 119) = false := by simpa using fun h => a119 (UScalar.eq_of_val_eq h)
    split
    all_goals first | (exact absurd rfl ‹_›) | simp [kinds,na116,na115,na108,na119]
  | a :: b :: c :: ys =>
    have no1 : ¬(a :: b :: c :: ys).length = (1#usize).val := by simp
    have no2 : ¬(a :: b :: c :: ys).length = (2#usize).val := by simp
    simp only [no1,no2,ite_false]
    rw [← be]
    have rest : kinds.find? (fun k => bytes s1 == k.1) =
        [([97,114,109,101,120,105,100,120],Collected.ArmExidx),([97,114,109,101,120,116,97,98],.ArmExtab)].find? fun k => bytes s1 == k.1 := by
      rw [be]
      simp [kinds,List.find?_cons]
    rw [rest]
    split
    · rename_i eight
      have eight : (a :: b :: c :: ys).length = 8 := eight
      simp only [lift,bind_ok]
      rw [cmp _ (by simp) eight,cmp _ (by simp) eight,lit,lit]
      simp only [List.map_cons,List.map_nil,List.find?_cons,List.find?_nil,
        show (97#u8).val = 97 from rfl,show (114#u8).val = 114 from rfl,show (109#u8).val = 109 from rfl,show (101#u8).val = 101 from rfl,show (120#u8).val = 120 from rfl,show (105#u8).val = 105 from rfl,show (100#u8).val = 100 from rfl,show (116#u8).val = 116 from rfl,show (98#u8).val = 98 from rfl]
      cases (bytes s1 == [97,114,109,101,120,105,100,120]) <;> cases (bytes s1 == [97,114,109,101,120,116,97,98]) <;>
        simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;> rfl
    · rename_i other
      have no (p : List Nat) (h : p.length = 8) : (bytes s1 == p) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact other (by have := congrArg List.length e; rw [be,List.length_map,h] at this; exact this)
      simp [List.find?_cons,no]

private def once : List Nat := [46,103,110,117,46,108,105,110,107,111,110,99,101,46]

private theorem kind_dotted {k rest : List Nat} (no : 46 ∉ k) :
    dotted (once ++ k) (once ++ rest) = (rest.takeWhile (· != 46) == k) := by
  rw [Bool.eq_iff_iff]
  simp only [dotted,Bool.or_eq_true,beq_iff_eq,List.append_cancel_left_eq,List.append_assoc,List.isPrefixOf_iff_prefix,
    List.prefix_append_right_inj]
  have all : ∀ x ∈ k, (x != 46) = true := fun x m => by simpa using fun e : x = 46 => no (e ▸ m)
  constructor
  · rintro (rfl | ⟨t,rfl⟩)
    · have := List.takeWhile_append_of_pos (l₂ := []) all
      simpa using this
    · rw [List.append_assoc,List.takeWhile_append_of_pos all]
      simp
  · intro h
    have parts := List.takeWhile_append_dropWhile (p := (· != 46)) (l := rest)
    rw [h] at parts
    cases d : rest.dropWhile (· != 46) with
    | nil =>
      rw [d,List.append_nil] at parts
      exact .inl parts.symm
    | cons x xs =>
      have x46 : x = 46 := by
        have := List.head_dropWhile_not (p := (· != 46)) (l := rest) (by rw [d]; simp)
        simpa [d] using this
      rw [d,x46] at parts
      exact .inr ⟨xs,by rw [← parts]; simp⟩

private theorem same_rows {n : List Nat} {key : List Nat} (rs : List Row) (ks : List (List Nat × Collected))
    (same : rs.map (fun r => (r.kind matches .dotted,ascii r.text,r.output)) = ks.map fun k => (true,once ++ k.1,k.2))
    (hits : ∀ k ∈ ks, dotted (once ++ k.1) n = (key == k.1)) :
    (rs.find? (·.hits n)).map (·.output) = (ks.find? fun k => key == k.1).map (·.2) := by
  induction rs generalizing ks with
  | nil => cases ks <;> simp_all
  | cons r rs ih =>
    cases ks with
    | nil => simp at same
    | cons k ks =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
      obtain ⟨⟨kind,text,out⟩,more⟩ := same
      have one : r.hits n = (key == k.1) := by
        rw [← hits k List.mem_cons_self,← text]
        obtain ⟨kind',_,_⟩ := r
        cases kind' <;> simp at kind
        rfl
      rw [List.find?_cons,List.find?_cons,one]
      cases key == k.1 with
      | true => simp [out]
      | false => exact ih ks more fun k m => hits k (List.mem_cons_of_mem _ m)

private theorem strip_exact (n : Slice Std.U8) (h) : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 14#usize)
    core.cmp.PartialEqU8 n (Array.make 14#usize [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,105#u8,110#u8,107#u8,111#u8,110#u8,99#u8,
      101#u8,46#u8] h) = ok (if once.isPrefixOf (bytes n) then some (n.cutAt 14).2 else none) := by
  rw [core.slice.Slice.strip_prefix_u8 _ n _ _ rfl]
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  have view : (Array.to_slice (Array.make 14#usize [46#u8,103#u8,110#u8,117#u8,46#u8,108#u8,105#u8,110#u8,107#u8,111#u8,110#u8,99#u8,
      101#u8,46#u8] h)).val.map UScalar.val = once := by simp [once]
  rw [List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take]
  unfold bytes
  rw [← view,List.length_map,← List.map_take]
  exact ⟨fun e => by rw [← e]; simp,fun e => List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) e.symm⟩

private theorem cut_exact (v : Slice Std.U8) : ∃ o1 it kind s1, core.slice.iter.IteratorSliceIter.position
      linkonce.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ⟨v,0⟩ () = ok (o1,it) ∧
    (match o1 with
      | none => ok (Slice.len v)
      | some «end» => ok «end») = ok kind ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v {«end» := kind} = ok s1 ∧
      bytes s1 = (bytes v).takeWhile (· != 46) := by
  have run := core.slice.iter.IteratorSliceIter.position_eq linkonce.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (fun x => decide (x = 46#u8)) (fun _ => rfl) v
  have ends (k : Std.Usize) (le : k.val ≤ v.val.length) : ∃ s1,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v {«end» := k} = ok s1 ∧ s1.val = v.val.take k.val := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index
    refine ⟨.from (v.val.take k.val) (by simp),?_,by simp⟩
    simp [show k.val ≤ v.length from le,List.slice]
  have words : (bytes v).takeWhile (· != 46) = (v.val.take (v.val.findIdx fun x => decide (x = 46#u8))).map UScalar.val := by
    unfold bytes
    rw [List.takeWhile_map]
    congr 1
    rw [List.takeWhile_eq_take_findIdx_not]
    congr 2
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Function.comp,Bool.not_eq_true',bne_eq_false_iff_eq,decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq h,fun h => by rw [h]; rfl⟩
  split at run
  · rename_i lt
    obtain ⟨m,mv,is⟩ : ∃ m : Std.Usize, m.val = v.val.findIdx (fun x => decide (x = 46#u8)) ∧ core.slice.iter.IteratorSliceIter.position
        linkonce.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ⟨v,0⟩ () = ok (some m,_) := ⟨_,by simp,run⟩
    obtain ⟨s1,cut,sv⟩ := ends m (by rw [mv]; exact Nat.le_of_lt lt)
    exact ⟨_,_,_,s1,is,rfl,cut,by rw [words]; unfold bytes; rw [sv,mv]⟩
  · rename_i ge
    obtain ⟨s1,cut,sv⟩ := ends (Slice.len v) (by simp)
    refine ⟨_,_,_,s1,run,rfl,cut,?_⟩
    rw [words]
    unfold bytes
    rw [sv,List.take_of_length_le (by simp),List.take_of_length_le (Nat.le_of_not_lt ge)]

private theorem linkonce_exact (n : Slice Std.U8) : linkonce n = ok ((linkRows.find? (·.hits (bytes n))).map (·.output)) := by
  unfold linkonce
  rw [lift,bind_ok,prefix_exact,bind_ok,lit,strip_exact,bind_ok]
  have first : linkRows = ⟨.dotted,".gnu.linkonce.d.rel.ro",.DataRelRo⟩ :: linkRows.tail := rfl
  have texts : linkRows.tail.map (fun r => (r.kind matches .dotted,ascii r.text,r.output)) =
      kinds.map fun k => (true,once ++ k.1,k.2) := by rfl
  have nodot : ∀ k ∈ kinds, 46 ∉ k.1 := by decide
  rw [first,List.find?_cons]
  change (if dotted (ascii ".gnu.linkonce.d.rel.ro") (bytes n) then _ else _) = ok (Option.map _ (match dotted (ascii ".gnu.linkonce.d.rel.ro") (bytes n) with
    | true => _ | false => _))
  cases dotted (ascii ".gnu.linkonce.d.rel.ro") (bytes n) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    by_cases pre : once.isPrefixOf (bytes n) = true
    · obtain ⟨rest,split_⟩ := List.isPrefixOf_iff_prefix.mp pre
      have rv : bytes (n.cutAt 14).2 = rest := by
        simp only [bytes,Slice.cutAt] at split_ ⊢
        change (Slice.from (n.val.drop 14) _).val.map UScalar.val = rest
        rw [show (Slice.from (n.val.drop 14) _).val = n.val.drop 14 by simp,List.map_drop,← split_]
        rfl
      simp only [pre,ite_true,core.option.Try.branch,bind_ok]
      obtain ⟨o1,it,kind,s1,at_,ends,cut,sv⟩ := cut_exact (n.cutAt 14).2
      rw [same_rows (key := rest.takeWhile (· != 46)) linkRows.tail kinds texts fun k m => by
        rw [← split_]
        exact kind_dotted (nodot k m)]
      rw [rv] at sv
      rw [← sv,← kind_exact s1]
      simp only [core.slice.Slice.iter,bind_ok,at_,uncurry]
      cases o1 <;> simp only [Result.ok.injEq] at ends <;> subst ends <;> simp only [bind_ok,cut] <;> rfl
    · simp only [pre,Bool.false_eq_true,ite_false,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
      have none_ : linkRows.tail.find? (·.hits (bytes n)) = none := by
        have all : ∀ r ∈ linkRows.tail, once.isPrefixOf (ascii r.text) = true ∧ (r.kind matches .dotted) = true := by decide
        refine List.find?_eq_none.mpr fun r m h => ?_
        obtain ⟨p,k⟩ := all r m
        refine pre (List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp p).trans ?_))
        obtain ⟨kind,text,_⟩ := r
        cases kind <;> simp at k
        simp only [Row.hits,hit,dotted,Bool.or_eq_true,beq_iff_eq] at h
        rcases h with h | h
        · rw [h]
        · exact (List.prefix_append _ _).trans (List.isPrefixOf_iff_prefix.mp h)
      rw [none_]
      rfl

private theorem arm116 (n : Slice Std.U8) : (do
    let s ← lift (Array.to_slice OUTPUT.text)
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.Text)
    else
      let s1 ← lift (Array.to_slice OUTPUT.tbss)
      let b2 ← section_prefix n s1
      if b2
      then ok (some Collected.Tbss)
      else
        let b3 ←
          core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n
            (Array.make 8#usize [
              46#u8, 116#u8, 99#u8, 111#u8, 109#u8, 109#u8, 111#u8, 110#u8
              ])
        if b3
        then ok (some Collected.Tbss)
        else
          let s2 ← lift (Array.to_slice OUTPUT.tdata)
          let b4 ← section_prefix n s2
          if b4
          then ok (some Collected.Tdata)
          else ok none) = ok (((left (some 116)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 116) = [⟨.dotted,".text",.Text⟩,⟨.dotted,".tbss",.Tbss⟩,⟨.alone,".tcommon",.Tbss⟩,⟨.dotted,".tdata",.Tdata⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w1,w2,w3,w4,out_text,out_tdata,out_tbss,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm100 (n : Slice Std.U8) : (do
    let s ← lift (Array.to_slice OUTPUT.data_rel_ro)
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.DataRelRo)
    else
      let s1 ← lift (Array.to_slice OUTPUT.data)
      let b2 ← section_prefix n s1
      if b2
      then ok (some Collected.Data)
      else ok none) = ok (((left (some 100)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 100) = [⟨.dotted,".data.rel.ro",.DataRelRo⟩,⟨.dotted,".data",.Data⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w5,w6,out_data,out_data_rel_ro,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm114 (n : Slice Std.U8) : (do
    let s ← lift (Array.to_slice OUTPUT.rodata)
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.Rodata)
    else ok none) = ok (((left (some 114)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 114) = [⟨.dotted,".rodata",.Rodata⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w7,out_rodata,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm115 (n : Slice Std.U8) : (do
    let s ←
      lift (Array.to_slice
        (Array.make 8#usize [
          46#u8, 115#u8, 114#u8, 111#u8, 100#u8, 97#u8, 116#u8, 97#u8
          ]))
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.Srodata)
    else ok none) = ok (((left (some 115)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 115) = [⟨.dotted,".srodata",.Srodata⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w8,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm98 (n : Slice Std.U8) : (do
    let s ← lift (Array.to_slice OUTPUT.bss)
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.Bss)
    else ok none) = ok (((left (some 98)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 98) = [⟨.dotted,".bss",.Bss⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w9,out_bss,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm105 (n : Slice Std.U8) : (do
    let s ←
      lift (Array.to_slice
        (Array.make 11#usize [
          46#u8, 105#u8, 110#u8, 105#u8, 116#u8, 95#u8, 97#u8, 114#u8,
          114#u8, 97#u8, 121#u8
          ]))
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.InitArray)
    else ok none) = ok (((left (some 105)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 105) = [⟨.dotted,".init_array",.InitArray⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w10,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm102 (n : Slice Std.U8) : (do
    let s ←
      lift (Array.to_slice
        (Array.make 11#usize [
          46#u8, 102#u8, 105#u8, 110#u8, 105#u8, 95#u8, 97#u8, 114#u8,
          114#u8, 97#u8, 121#u8
          ]))
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.FiniArray)
    else ok none) = ok (((left (some 102)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 102) = [⟨.dotted,".fini_array",.FiniArray⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w11,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm103 (n : Slice Std.U8) : (do
    let s ← lift (Array.to_slice OUTPUT.gcc_except_table)
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.GccExceptTable)
    else linkonce n) = ok (((left (some 103)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 103) = ⟨.dotted,".gcc_except_table",.GccExceptTable⟩ :: linkRows from rfl]
  simp only [List.find?_cons,Row.hits,hit,w12,out_gcc_except_table,linkonce_exact,lift,bind_ok,prefix_exact]
  split <;> simp_all [Row.hits,hit]

private theorem arm112 (n : Slice Std.U8) : (do
    let b1 ←
      core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n
        (Array.make 14#usize [
          46#u8, 112#u8, 114#u8, 101#u8, 105#u8, 110#u8, 105#u8, 116#u8,
          95#u8, 97#u8, 114#u8, 114#u8, 97#u8, 121#u8
          ])
    if b1
    then ok (some Collected.PreinitArray)
    else ok none) = ok (((left (some 112)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 112) = [⟨.alone,".preinit_array",.PreinitArray⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w28,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm65 (n : Slice Std.U8) (nine : ((bytes n) == [76,65,82,71,69,95,67,79,77,77,79,78]) = false) : (do
    let s ←
      lift (Array.to_slice
        (Array.make 10#usize [
          46#u8, 65#u8, 82#u8, 77#u8, 46#u8, 101#u8, 120#u8, 105#u8,
          100#u8, 120#u8
          ]))
    let b1 ← core.slice.Slice.starts_with core.cmp.PartialEqU8 n s
    if b1
    then ok (some Collected.ArmExidx)
    else
      let s1 ←
        lift (Array.to_slice
          (Array.make 10#usize [
            46#u8, 65#u8, 82#u8, 77#u8, 46#u8, 101#u8, 120#u8, 116#u8,
            97#u8, 98#u8
            ]))
      let b2 ←
        core.slice.Slice.starts_with core.cmp.PartialEqU8 n s1
      if b2
      then ok (some Collected.ArmExtab)
      else ok none) = ok (((left (some 65)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 65) = [⟨.alone,"LARGE_COMMON",.Lbss⟩,⟨.starts,".ARM.exidx",.ArmExidx⟩,⟨.starts,".ARM.extab",.ArmExtab⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w0,w29,w30,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil,nine]
  repeat' split
  all_goals first | rfl | simp_all

private theorem arm108 (n : Slice Std.U8) : (do
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [
          46#u8, 108#u8, 100#u8, 97#u8, 116#u8, 97#u8
          ]))
    let b1 ← section_prefix n s
    if b1
    then ok (some Collected.Ldata)
    else
      let s1 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            46#u8, 108#u8, 114#u8, 111#u8, 100#u8, 97#u8, 116#u8, 97#u8
            ]))
      let b2 ← section_prefix n s1
      if b2
      then ok (some Collected.Lrodata)
      else
        let s2 ←
          lift (Array.to_slice
            (Array.make 5#usize [ 46#u8, 108#u8, 98#u8, 115#u8, 115#u8 ]))
        let b3 ← section_prefix n s2
        if b3
        then ok (some Collected.Lbss)
        else ok none) = ok (((left (some 108)).find? (·.hits (bytes n))).map (·.output)) := by
  rw [show left (some 108) = [⟨.dotted,".ldata",.Ldata⟩,⟨.dotted,".lrodata",.Lrodata⟩,⟨.dotted,".lbss",.Lbss⟩] from rfl]
  simp only [List.find?_cons,List.find?_nil,Row.hits,hit,w31,w32,w33,lift,bind_ok,prefix_exact,array_exact,starts,lit,List.map_cons,List.map_nil]
  repeat' split
  all_goals first | rfl | simp_all

/-- The name's bytes find the row that `rows` finds. -/
theorem collector_exact (n : Slice Std.U8) : collector n = ok (found (bytes n)) := by
  have at_ : (bytes n)[1]? = n.val[1]?.map UScalar.val := by simp [bytes]
  have view : List.map UScalar.val [76#u8,65#u8,82#u8,71#u8,69#u8,95#u8,67#u8,79#u8,77#u8,77#u8,79#u8,78#u8] =
      [76,65,82,71,69,95,67,79,77,77,79,78] := rfl
  unfold collector
  rw [array_exact,bind_ok,found_left,at_,second]
  rw [show (Array.make 12#usize [76#u8,65#u8,82#u8,71#u8,69#u8,95#u8,67#u8,79#u8,77#u8,77#u8,79#u8,78#u8] _).val.map UScalar.val =
    [76,65,82,71,69,95,67,79,77,77,79,78] by simp]
  by_cases big : bytes n = [76,65,82,71,69,95,67,79,77,77,79,78]
  · have byte : n.val[1]?.map UScalar.val = some 65 := by rw [← at_,big]; rfl
    rw [byte,big]
    rfl
  · have nine : (bytes n == [76,65,82,71,69,95,67,79,77,77,79,78]) = false := by simpa using big
    rw [nine,ite_eq_right Bool.false_ne_true,bind_ok]
    cases n.val[1]? with
    | none =>
      rw [show left (Option.map UScalar.val none) = [] from rfl]
      rfl
    | some c =>
      by_cases c116 : c = 116#u8
      · subst c116
        exact arm116 n
      by_cases c100 : c = 100#u8
      · subst c100
        exact arm100 n
      by_cases c114 : c = 114#u8
      · subst c114
        exact arm114 n
      by_cases c115 : c = 115#u8
      · subst c115
        exact arm115 n
      by_cases c98 : c = 98#u8
      · subst c98
        exact arm98 n
      by_cases c105 : c = 105#u8
      · subst c105
        exact arm105 n
      by_cases c102 : c = 102#u8
      · subst c102
        exact arm102 n
      by_cases c103 : c = 103#u8
      · subst c103
        exact arm103 n
      by_cases c112 : c = 112#u8
      · subst c112
        exact arm112 n
      by_cases c65 : c = 65#u8
      · subst c65
        exact arm65 n nine
      by_cases c108 : c = 108#u8
      · subst c108
        exact arm108 n
      rw [show left (Option.map UScalar.val (some c)) = [] from no_row (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨fun h => c65 (UScalar.eq_of_val_eq h),fun h => c98 (UScalar.eq_of_val_eq h),fun h => c100 (UScalar.eq_of_val_eq h),fun h => c102 (UScalar.eq_of_val_eq h),fun h => c103 (UScalar.eq_of_val_eq h),fun h => c105 (UScalar.eq_of_val_eq h),fun h => c108 (UScalar.eq_of_val_eq h),fun h => c112 (UScalar.eq_of_val_eq h),fun h => c114 (UScalar.eq_of_val_eq h),fun h => c115 (UScalar.eq_of_val_eq h),fun h => c116 (UScalar.eq_of_val_eq h)⟩)]
      split
      · rfl
      · rename_i same
        cases same
        split
        all_goals first | (exact absurd rfl ‹_›) | rfl

/-! ## The reference linker -/

/-- The name of an output section. -/
def spelled : Collected → String
  | .Text => ".text"
  | .Tbss => ".tbss"
  | .Tdata => ".tdata"
  | .DataRelRo => ".data.rel.ro"
  | .Data => ".data"
  | .Rodata => ".rodata"
  | .Srodata => ".srodata"
  | .Bss => ".bss"
  | .InitArray => ".init_array"
  | .FiniArray => ".fini_array"
  | .GccExceptTable => ".gcc_except_table"
  | .Ldata => ".ldata"
  | .Lrodata => ".lrodata"
  | .Lbss => ".lbss"
  | .PreinitArray => ".preinit_array"
  | .ArmExidx => ".ARM.exidx"
  | .ArmExtab => ".ARM.extab"
  | .DebugInfo => ".debug_info"
  | .DebugLine => ".debug_line"
  | .GnuExtab => ".gnu_extab"

private theorem table : COLLECTED.val.map bytes = [[46,116,101,120,116],[46,114,111,100,97,116,97],[46,100,97,116,97],[46,98,115,115],[46,116,100,97,116,97],[46,116,98,115,115],[46,100,97,116,97,46,114,101,108,46,114,111],[46,103,99,99,95,101,120,99,101,112,116,95,116,97,98,108,101],[46,115,114,111,100,97,116,97],[46,105,110,105,116,95,97,114,114,97,121],[46,102,105,110,105,95,97,114,114,97,121],[46,112,114,101,105,110,105,116,95,97,114,114,97,121],[46,65,82,77,46,101,120,105,100,120],[46,65,82,77,46,101,120,116,97,98],[46,108,100,97,116,97],[46,108,114,111,100,97,116,97],[46,108,98,115,115],[46,100,101,98,117,103,95,105,110,102,111],[46,100,101,98,117,103,95,108,105,110,101],[46,103,110,117,95,101,120,116,97,98]] := by
  simp [COLLECTED,OUTPUT,bytes]

theorem name_exact (c : Collected) : ∃ s, Collected.name c = ok s ∧ bytes s = ascii (spelled c) := by
  have row (i : Std.Usize) (x : List Nat) (h : (COLLECTED.val.map bytes)[i.val]? = some x) :
      ∃ s, Array.index_usize COLLECTED i = ok s ∧ bytes s = x := by
    rw [List.getElem?_map] at h
    obtain ⟨y,here,yx⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨z,run,v⟩ := Straight.result (Array.index_usize_spec COLLECTED i lt)
    exact ⟨z,run,by rw [← yx,← e,v]⟩
  rw [table] at row
  unfold Collected.name
  cases c <;> simp only [lift,bind_ok] <;> refine row _ _ ?_ <;>
    simp [Discriminant.read_discriminant,Collected.read_discriminant,IScalar.hcast_val_eq,spelled] <;>
    first | rfl | (rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> rfl)

/-- Names that both linkers collect: alone or in front of a dot. -/
def both : List (String × String) := [(".text",".text"),(".tbss",".tbss"),(".tdata",".tdata"),(".data.rel.ro",".data.rel.ro"),(".data",".data"),
   (".rodata",".rodata"),(".bss",".bss"),(".init_array",".init_array"),(".fini_array",".fini_array"),(".gcc_except_table",".gcc_except_table"),
   (".gnu.linkonce.d.rel.ro",".data.rel.ro"),(".gnu.linkonce.t",".text"),(".gnu.linkonce.td",".tdata"),(".gnu.linkonce.tb",".tbss"),(".gnu.linkonce.r",".rodata"),
   (".gnu.linkonce.d",".data"),(".gnu.linkonce.b",".bss"),(".gnu.linkonce.l",".ldata"),(".gnu.linkonce.lr",".lrodata"),(".gnu.linkonce.lb",".lbss"),
   (".ldata",".ldata"),(".lrodata",".lrodata"),(".lbss",".lbss")]

/-- Bald collects these on its own, for other machines or old compilers. -/
def extra : List Row := rows.filter fun r => !both.any fun b => b.1 == r.text

/-- Names about which the two can differ. Old sections of a kind, such as
`.gnu.linkonce.t`, always have another part. Bald's callers handle `.ctors`,
`.dtors` and `.stub` before `output_name`. -/
def Odd (n : List Nat) : Prop :=
  (extra.any (·.hits n) = true ∧ n ≠ ascii ".preinit_array") ∨ ([".ctors",".dtors",".stub"].any fun t => dotted (ascii t) n) = true ∨
    ∃ b ∈ both, n = ascii b.1 ∧ once <+: n

private theorem dropped {α : Type} (p keep : α → Bool) (xs : List α) (no : ∀ x ∈ xs, keep x = false → p x = false) :
    xs.find? p = (xs.filter keep).find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih := ih fun y m => no y (List.mem_cons_of_mem _ m)
    cases k : keep x with
    | true => rw [List.filter_cons_of_pos k,List.find?_cons,List.find?_cons,ih]
    | false => rw [List.filter_cons_of_neg (by simp [k]),List.find?_cons,no x List.mem_cons_self k,ih]

/-- Two orders of the same entries, longer names first, find the same output. -/
private theorem agree (xs ys : List (List Nat × String)) (n : List Nat) (ab : ∀ x ∈ xs, x ∈ ys) (ba : ∀ y ∈ ys, y ∈ xs)
    (ox : xs.Pairwise fun a b => a.2 = b.2 ∨ (a.1 ++ [46] <+: b.1 ++ [46] ∨ b.1 ++ [46] <+: a.1 ++ [46] → b.1.length < a.1.length))
    (oy : ys.Pairwise fun a b => a.2 = b.2 ∨ (a.1 ++ [46] <+: b.1 ++ [46] ∨ b.1 ++ [46] <+: a.1 ++ [46] → b.1.length < a.1.length)) :
    (xs.find? fun x => dotted x.1 n).map (·.2) = (ys.find? fun x => dotted x.1 n).map (·.2) := by
  have pre {p : List Nat} (h : dotted p n = true) : p ++ [46] <+: n ++ [46] := by
    simp only [dotted,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · rw [h]
    · exact (List.isPrefixOf_iff_prefix.mp h).trans (List.prefix_append _ _)
  -- The first hit comes before every other one.
  have best (zs : List (List Nat × String))
      (oz : zs.Pairwise fun a b => a.2 = b.2 ∨ (a.1 ++ [46] <+: b.1 ++ [46] ∨ b.1 ++ [46] <+: a.1 ++ [46] → b.1.length < a.1.length)) {a b : List Nat × String}
      (f : zs.find? (fun x => dotted x.1 n) = some a) (m : b ∈ zs) (h : dotted b.1 n = true) :
      a.2 = b.2 ∨ b.1.length < a.1.length := by
    obtain ⟨ha,l,r,rfl,none_⟩ := List.find?_eq_some_iff_append.mp f
    rcases List.mem_append.mp m with m | m
    · have := none_ b m
      simp [h] at this
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl rfl
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp oz).2.1).1 b m
        exact this.imp id fun g => g (List.prefix_or_prefix_of_prefix (pre ha) (pre h))
  cases f : xs.find? fun x => dotted x.1 n with
  | none =>
    have : ys.find? (fun x => dotted x.1 n) = none :=
      List.find?_eq_none.mpr fun y m => List.find?_eq_none.mp f y (ba y m)
    rw [this]
  | some a =>
    cases g : ys.find? fun x => dotted x.1 n with
    | none => exact absurd (by simpa using List.find?_some f) (List.find?_eq_none.mp g a (ab a (List.mem_of_find?_eq_some f)))
    | some b =>
      have one := best xs ox f (ba b (List.mem_of_find?_eq_some g)) (by simpa using List.find?_some g)
      have two := best ys oy g (ab a (List.mem_of_find?_eq_some f)) (by simpa using List.find?_some f)
      simp only [Option.map_some,Option.some.injEq]
      rcases one with e | one
      · exact e
      · rcases two with e | two
        · exact e.symm
        · omega

/-- `rows` as pairs of a name and an output. -/
theorem found_both {n : List Nat} (plain : ¬Odd n) (own : n ≠ ascii ".preinit_array") : (found n).map (ascii ∘ spelled) =
    ((both.map fun b => (ascii b.1,b.2)).find? fun b => dotted b.1 n).map (ascii ·.2) := by
  unfold found
  rw [dropped (·.hits n) (fun r => both.any fun b => b.1 == r.text) rows]
  · have shape : (rows.filter fun r => both.any fun b => b.1 == r.text).map (fun r => (r.kind matches .dotted,r.text,spelled r.output)) =
        both.map fun b => (true,b.1,b.2) := by decide +kernel
    revert shape
    generalize rows.filter (fun r => both.any fun b => b.1 == r.text) = rs
    generalize both = bs
    intro shape
    induction rs generalizing bs with
    | nil => cases bs <;> simp_all
    | cons r rs ih =>
      cases bs with
      | nil => simp at shape
      | cons b bs =>
        simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at shape
        obtain ⟨⟨kind,text,out⟩,more⟩ := shape
        have one : r.hits n = dotted (ascii b.1) n := by
          rw [← text]
          obtain ⟨kind',_,_⟩ := r
          cases kind' <;> simp at kind
          rfl
        rw [List.map_cons,List.find?_cons,List.find?_cons,one]
        cases dotted (ascii b.1) n with
        | true => simp [out]
        | false => exact ih bs more
  · intro r m k
    cases h : r.hits n with
    | false => rfl
    | true =>
      refine (plain (.inl ⟨List.any_eq_true.mpr ⟨r,List.mem_filter.mpr ⟨m,?_⟩,h⟩,own⟩)).elim
      simpa using k

/-- The reference's records as pairs, in its order. The prefixes end in a dot. -/
def expand (r : LinkReference.Named.Collected) : List (String × String) :=
  r.names.map (·,r.name) ++ r.prefixes.map fun p => (String.ofList p.toList.dropLast,r.name)

def theirs : List (String × String) := LinkReference.Named.collected.flatMap expand

private theorem ascii_dot (t : String) : ascii (t ++ ".") = ascii t ++ [46] := by
  unfold ascii
  rw [String.toList_append,List.map_append]
  rfl

private theorem any_same {α : Type} {xs : List α} {p q : α → Bool} (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.any_cons,List.any_cons,h x List.mem_cons_self,ih fun y m => h y (List.mem_cons_of_mem _ m)]

theorem collector_theirs {n : List Nat} (plain : ¬Odd n) : ((LinkReference.Named.collector n).map (·.name)) =
    (theirs.find? fun b => dotted (ascii b.1) n).map (·.2) := by
  have one : ∀ r ∈ LinkReference.Named.collected,
      ((r.names.any fun t => n == ascii t || (ascii (t ++ ".")).isPrefixOf n) || r.prefixes.any fun t => (ascii t).isPrefixOf n) =
        (expand r).any fun b => dotted (ascii b.1) n := by
    have ends : ∀ r ∈ LinkReference.Named.collected, ∀ p ∈ r.prefixes, ascii p = ascii (String.ofList p.toList.dropLast) ++ [46] ∧
        (∃ b ∈ both, b.1 = String.ofList p.toList.dropLast) ∧ once.isPrefixOf (ascii (String.ofList p.toList.dropLast)) = true := by
      decide +kernel
    intro r m
    unfold expand
    rw [List.any_append,List.any_map,List.any_map]
    congr 1
    · refine any_same fun t _ => ?_
      simp only [Function.comp,dotted,ascii_dot]
    · refine any_same fun t mt => ?_
      obtain ⟨dot,⟨b,mb,name_⟩,pre⟩ := ends r m t mt
      have no : (n == ascii (String.ofList t.toList.dropLast)) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact plain (.inr (.inr ⟨b,mb,by rw [name_]; exact e,by rw [e]; exact List.isPrefixOf_iff_prefix.mp pre⟩))
      simp only [Function.comp,dotted,no,Bool.false_or]
      rw [dot]
  unfold LinkReference.Named.collector theirs
  revert one
  generalize LinkReference.Named.collected = rs
  intro one
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.find?_cons,one r List.mem_cons_self,List.flatMap_cons,List.find?_append]
    have named : ∀ b ∈ expand r, b.2 = r.name := by
      intro b m
      simp only [expand,List.mem_append,List.mem_map] at m
      rcases m with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
    cases f : (expand r).find? fun b => dotted (ascii b.1) n with
    | some b =>
      have : ((expand r).any fun b => dotted (ascii b.1) n) = true :=
        List.any_eq_true.mpr ⟨b,List.mem_of_find?_eq_some f,by simpa using List.find?_some f⟩
      rw [this]
      simp [named b (List.mem_of_find?_eq_some f)]
    | none =>
      have : ((expand r).any fun b => dotted (ascii b.1) n) = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨b,m,h⟩ := List.any_eq_true.mp h
        exact List.find?_eq_none.mp f b m h
      rw [this]
      exact ih fun r m => one r (List.mem_cons_of_mem _ m)

theorem names_agree {n : List Nat} (plain : ¬Odd n) : ((found n).map (ascii ∘ spelled)).getD n = LinkReference.Named.outputName n := by
  by_cases own : n = ascii ".preinit_array"
  · subst own
    decide +kernel
  · rw [found_both plain own]
    unfold LinkReference.Named.outputName
    have pairs (xs : List (String × String)) : ((xs.map fun b => (ascii b.1,b.2)).find? fun b => dotted b.1 n).map (·.2) =
        (xs.find? fun b => dotted (ascii b.1) n).map (·.2) := by
      rw [List.find?_map,Option.map_map]
      rfl
    have kept := dropped (fun b : String × String => dotted (ascii b.1) n) (fun b => !([".ctors",".dtors",".stub"].contains b.1)) theirs
      fun b _ k => by
        cases h : dotted (ascii b.1) n with
        | false => rfl
        | true =>
          refine (plain (.inr (.inl (List.any_eq_true.mpr ⟨b.1,?_,h⟩)))).elim
          have k : [".ctors",".dtors",".stub"].contains b.1 = true := by simpa only [Bool.not_eq_false'] using k
          simpa using k
    have same := agree (both.map fun b => (ascii b.1,b.2))
      ((theirs.filter fun b => !([".ctors",".dtors",".stub"].contains b.1)).map fun b => (ascii b.1,b.2)) n
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [pairs,pairs,← kept,← collector_theirs plain] at same
    have named (x : Option (List Nat × String)) : x.map (fun b => ascii b.2) = (x.map (·.2)).map ascii := by cases x <;> rfl
    rw [show (fun b : List Nat × String => ascii b.2) = (fun b => ascii b.2) from rfl,named,pairs,same,Option.map_map]
    rfl

/-- For other names, `output_name` gives the reference's output section. -/
theorem output_name_exact (n : Slice Std.U8) (plain : ¬Odd (bytes n)) :
    ∃ s, output_name n = ok s ∧ bytes s = LinkReference.Named.outputName (bytes n) := by
  rw [← names_agree plain]
  unfold output_name
  rw [collector_exact,bind_ok]
  cases found (bytes n) with
  | none => exact ⟨n,rfl,rfl⟩
  | some c => exact name_exact c

/-! ## The table that the merging and layout proofs use -/

/-- What a row needs of the name, up to a dot at its end. -/
def Row.key (r : Row) : List Nat := match r.kind with
  | .starts => ascii r.text
  | _ => ascii r.text ++ [46]

private theorem hits_key {r : Row} {n : List Nat} (h : r.hits n = true) : r.key <+: n ++ [46] := by
  obtain ⟨kind,text,_⟩ := r
  cases kind with
  | dotted =>
    simp only [Row.hits,hit,dotted,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · simp [Row.key,h]
    · exact (List.isPrefixOf_iff_prefix.mp h).trans (List.prefix_append _ _)
  | alone =>
    simp only [Row.hits,hit,beq_iff_eq] at h
    simp [Row.key,h]
  | starts => exact (List.isPrefixOf_iff_prefix.mp (show (ascii text).isPrefixOf n = true from h)).trans (List.prefix_append _ _)

def Before (a b : Row) : Prop := spelled a.output = spelled b.output ∨ (a.key <+: b.key ∨ b.key <+: a.key → b.key.length < a.key.length)

instance (a b : Row) : Decidable (Before a b) := by unfold Before; infer_instance

private theorem rows_agree (xs ys : List Row) (n : List Nat) (ab : ∀ x ∈ xs, ∃ y ∈ ys, y.kind = x.kind ∧ y.text = x.text ∧ spelled y.output = spelled x.output)
    (ba : ∀ y ∈ ys, ∃ x ∈ xs, x.kind = y.kind ∧ x.text = y.text ∧ spelled x.output = spelled y.output)
    (ox : xs.Pairwise Before) (oy : ys.Pairwise Before) :
    (xs.find? (·.hits n)).map (spelled ·.output) = (ys.find? (·.hits n)).map (spelled ·.output) := by
  have same {a b : Row} (k : a.kind = b.kind) (t : a.text = b.text) : a.hits n = b.hits n ∧ a.key = b.key := by
    unfold Row.hits Row.key
    rw [k,t]
    exact ⟨rfl,rfl⟩
  have best (zs : List Row) (oz : zs.Pairwise Before) {a b : Row} (f : zs.find? (·.hits n) = some a) (m : b ∈ zs) (h : b.hits n = true) :
      spelled a.output = spelled b.output ∨ b.key.length < a.key.length := by
    obtain ⟨ha,l,r,rfl,none_⟩ := List.find?_eq_some_iff_append.mp f
    rcases List.mem_append.mp m with m | m
    · have := none_ b m
      simp [h] at this
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl rfl
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp oz).2.1).1 b m
        exact this.imp id fun g => g (List.prefix_or_prefix_of_prefix (hits_key ha) (hits_key h))
  cases f : xs.find? (·.hits n) with
  | none =>
    have : ys.find? (·.hits n) = none := List.find?_eq_none.mpr fun y m h => by
      obtain ⟨x,mx,k,t,_⟩ := ba y m
      exact List.find?_eq_none.mp f x mx (by rw [(same k t).1]; exact h)
    rw [this]
  | some a =>
    have ha : a.hits n = true := by simpa using List.find?_some f
    obtain ⟨a',ma,ka,ta,oa⟩ := ab a (List.mem_of_find?_eq_some f)
    cases g : ys.find? (·.hits n) with
    | none => exact absurd (by rw [(same ka ta).1]; exact ha) (List.find?_eq_none.mp g a' ma)
    | some b =>
      have hb : b.hits n = true := by simpa using List.find?_some g
      obtain ⟨b',mb,kb,tb,ob⟩ := ba b (List.mem_of_find?_eq_some g)
      have one := best xs ox f mb (by rw [(same kb tb).1]; exact hb)
      have two := best ys oy g ma (by rw [(same ka ta).1]; exact ha)
      rw [ob,(same kb tb).2] at one
      rw [oa,(same ka ta).2] at two
      simp only [Option.map_some,Option.some.injEq]
      rcases one with e | one
      · exact e
      · rcases two with e | two
        · exact e.symm
        · omega

private def stemRows : List Row := [⟨.dotted,".text",.Text⟩,⟨.dotted,".tbss",.Tbss⟩,⟨.dotted,".tdata",.Tdata⟩,⟨.dotted,".data.rel.ro",.DataRelRo⟩,⟨.dotted,".data",.Data⟩,⟨.dotted,".rodata",.Rodata⟩,⟨.dotted,".srodata",.Srodata⟩,⟨.dotted,".bss",.Bss⟩,⟨.dotted,".init_array",.InitArray⟩,⟨.dotted,".fini_array",.FiniArray⟩,⟨.dotted,".gcc_except_table",.GccExceptTable⟩,⟨.dotted,".ldata",.Ldata⟩,⟨.dotted,".lrodata",.Lrodata⟩,⟨.dotted,".lbss",.Lbss⟩]

/-- The rows in the order of `Rust.canonical`. -/
private def theirRows : List Row := ⟨.alone,"LARGE_COMMON",.Lbss⟩ :: ⟨.alone,".tcommon",.Tbss⟩ :: stemRows ++
  ⟨.starts,".ARM.exidx",.ArmExidx⟩ :: ⟨.starts,".ARM.extab",.ArmExtab⟩ :: linkRows

private abbrev outName (r : Row) : List Nat := ascii (spelled r.output)

private theorem link_rows (n : List Nat) : (if dotted (ascii ".gnu.linkonce.d.rel.ro") n = true then ascii ".data.rel.ro"
    else if once.isPrefixOf n = true then
      ((List.lookup ((n.drop once.length).takeWhile (· != 46)) Relr.Dynamic.Merge.Rust.linkonce).getD n) else n) =
    ((linkRows.find? (·.hits n)).map outName).getD n := by
  have first : linkRows = ⟨.dotted,".gnu.linkonce.d.rel.ro",.DataRelRo⟩ :: linkRows.tail := rfl
  have texts : linkRows.tail.map (fun r => (r.kind matches .dotted,ascii r.text,r.output)) =
      kinds.map fun k => (true,once ++ k.1,k.2) := by rfl
  have nodot : ∀ k ∈ kinds, 46 ∉ k.1 := by decide
  have table_ : Relr.Dynamic.Merge.Rust.linkonce = kinds.map fun k => (k.1,ascii (spelled k.2)) := by decide +kernel
  rw [first,List.find?_cons]
  change _ = ((match dotted (ascii ".gnu.linkonce.d.rel.ro") n with | true => _ | false => _ : Option Row).map outName).getD n
  cases dotted (ascii ".gnu.linkonce.d.rel.ro") n with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    by_cases pre : once.isPrefixOf n = true
    · obtain ⟨rest,rfl⟩ := List.isPrefixOf_iff_prefix.mp pre
      have rows_ := same_rows (n := once ++ rest) (key := rest.takeWhile (· != 46)) linkRows.tail kinds texts
        fun k m => kind_dotted (nodot k m)
      rw [ite_eq_left pre,List.drop_left,table_]
      have look (key : List Nat) (ks : List (List Nat × Collected)) : List.lookup key (ks.map fun k => (k.1,ascii (spelled k.2))) =
          ((ks.find? fun k => key == k.1).map (·.2)).map (ascii ∘ spelled) := by
        induction ks with
        | nil => rfl
        | cons k ks ih =>
          rw [List.map_cons,List.lookup_cons,List.find?_cons]
          cases key == k.1 with
          | true => rfl
          | false => exact ih
      rw [look,← rows_,Option.map_map]
      rfl
    · have none_ : linkRows.tail.find? (·.hits n) = none := by
        have all : ∀ r ∈ linkRows.tail, once.isPrefixOf (ascii r.text) = true ∧ (r.kind matches .dotted) = true := by decide
        refine List.find?_eq_none.mpr fun r m h => ?_
        obtain ⟨p,k⟩ := all r m
        refine pre (List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp p).trans ?_))
        obtain ⟨kind,text,_⟩ := r
        cases kind <;> simp at k
        simp only [Row.hits,hit,dotted,Bool.or_eq_true,beq_iff_eq] at h
        rcases h with h | h
        · rw [h]
        · exact (List.prefix_append _ _).trans (List.isPrefixOf_iff_prefix.mp h)
      rw [none_,ite_eq_right pre]
      rfl

private theorem folded (n : List Nat) (rs : List Row) : (rs.find? fun x => match x.kind,ascii x.text,n with
      | .dotted,p,n => dotted p n
      | .alone,p,n => n == p
      | .starts,p,n => p.isPrefixOf n) = rs.find? (·.hits n) := rfl

open Relr.Dynamic.Merge in
theorem canonical_rows (n : List Nat) : Rust.canonical n = ((theirRows.find? (·.hits n)).map outName).getD n := by
  have stems_ : Rust.stems.find? (fun s => Relr.Dynamic.Merge.dotted s n) = (stemRows.find? (·.hits n)).map outName := by
    have names_ : Rust.stems = stemRows.map fun r => ascii r.text := by decide +kernel
    have shape : ∀ r ∈ stemRows, (r.kind matches .dotted) = true ∧ spelled r.output = r.text := by decide +kernel
    rw [names_]
    revert shape
    generalize stemRows = rs
    intro shape
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨k,o⟩ := shape r List.mem_cons_self
      have one : Relr.Dynamic.Merge.dotted (ascii r.text) n = r.hits n := by
        obtain ⟨kind,_,_⟩ := r
        cases kind <;> simp at k
        simp only [Relr.Dynamic.Merge.dotted,Row.hits,hit,dotted]
        rw [Bool.beq_comm (a := n)]
      rw [List.map_cons,List.find?_cons,List.find?_cons,one]
      cases r.hits n with
      | true => exact congrArg (some ∘ ascii) o.symm
      | false => exact ih fun r m => shape r (List.mem_cons_of_mem _ m)
  unfold Rust.canonical theirRows
  simp only [Id.run]
  rw [show str "LARGE_COMMON" = ascii "LARGE_COMMON" by decide,show str ".tcommon" = ascii ".tcommon" by decide,
    show str ".ARM.exidx" = ascii ".ARM.exidx" by decide,show str ".ARM.extab" = ascii ".ARM.extab" by decide,
    show str ".gnu.linkonce.d.rel.ro" = ascii ".gnu.linkonce.d.rel.ro" by decide,show str ".gnu.linkonce." = once by decide,
    show str ".lbss" = ascii ".lbss" by decide,show str ".tbss" = ascii ".tbss" by decide,
    show str ".data.rel.ro" = ascii ".data.rel.ro" by decide,stems_]
  rw [List.cons_append,List.cons_append,List.find?_cons,List.find?_cons,List.find?_append,List.find?_cons,List.find?_cons]
  simp only [Row.hits,hit,folded]
  cases n == ascii "LARGE_COMMON" with
  | true => rfl
  | false =>
    cases n == ascii ".tcommon" with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      cases stemRows.find? (·.hits n) with
      | some r => rfl
      | none =>
        simp only [Option.map_none,Option.none_or]
        cases a : (ascii ".ARM.exidx").isPrefixOf n with
        | true =>
          simp only [List.forIn_cons,a,ite_true]
          rfl
        | false =>
          cases b : (ascii ".ARM.extab").isPrefixOf n with
          | true =>
            simp only [List.forIn_cons,a,b,Bool.false_eq_true,ite_false,ite_true]
            rfl
          | false =>
            simp only [List.forIn_cons,List.forIn_nil,a,b,Bool.false_eq_true,ite_false]
            refine Eq.trans ?_ (link_rows n)
            have turned : Relr.Dynamic.Merge.dotted (ascii ".gnu.linkonce.d.rel.ro") n = dotted (ascii ".gnu.linkonce.d.rel.ro") n := by
              unfold Relr.Dynamic.Merge.dotted dotted
              rw [Bool.beq_comm]
            rw [turned]
            cases dotted (ascii ".gnu.linkonce.d.rel.ro") n with
            | true => rfl
            | false => cases once.isPrefixOf n <;> rfl

/-- The name table of the merging and layout proofs is the translated function, for every name. -/
theorem canonical_exact (n : List Nat) : Relr.Dynamic.Merge.Rust.canonical n = ((found n).map (ascii ∘ spelled)).getD n := by
  rw [canonical_rows]
  by_cases own : n = ascii ".preinit_array"
  · subst own
    decide +kernel
  · have drop : rows.find? (·.hits n) = (rows.filter fun r => r.text != ".preinit_array").find? (·.hits n) := by
      refine dropped _ _ rows fun r m k => ?_
      have all : ∀ r ∈ rows, (r.text != ".preinit_array") = false → (r.kind matches .alone) = true := by decide +kernel
      have alone := all r m k
      have text : r.text = ".preinit_array" := by simpa using k
      obtain ⟨kind,t,_⟩ := r
      cases kind <;> simp at alone
      simp only at text
      subst text
      simpa [Row.hits,hit] using own
    have same := rows_agree theirRows (rows.filter fun r => r.text != ".preinit_array") n
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    unfold found
    rw [drop,Option.map_map]
    have named (x : Option Row) : x.map outName = (x.map (spelled ·.output)).map ascii := by cases x <;> rfl
    rw [show ((ascii ∘ spelled) ∘ Row.output) = outName from rfl,named,named,same]

#print axioms canonical_exact
#print axioms output_name_exact
#print axioms collector_exact
end OutputNames
