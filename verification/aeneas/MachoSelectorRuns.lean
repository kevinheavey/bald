import MachoSlotRuns

/-! The selector stubs that an object uses, as runs of addresses with one stride. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_incr_slots_state.selector_refs
open core.iter.traits.iterator
open MachoSlotRuns
namespace MachoSelectorRuns
set_option linter.unusedSimpArgs false

abbrev first (r : Octets) : Nat := Stub.unsigned (Stub.field r 0 8)
abbrev many (r : Octets) : Nat := Stub.unsigned (Stub.field r 8 4)
abbrev stride (r : Octets) : Nat := Stub.unsigned (Stub.field r 12 4)

/-- The addresses of a run. -/
def expand (r : Octets) : List Nat := (List.range (many r)).map fun i => first r + i * stride r

/-- All addresses in a table of runs. -/
def addresses (l : Octets) : List Nat := (rows l).flatMap expand

/-- A run has an address, and its last one fits. -/
def Complete (r : Octets) : Prop := many r ≠ 0 ∧ first r + (many r - 1) * stride r < 2 ^ 64

theorem run_read (row : Std.Array Std.U8 16#usize) : ∃ a c s, run row = ok (a,c,s) ∧
    a.val = first row.val ∧ c.val = many row.val ∧ s.val = stride row.val := by
  have full : row.to_slice.val = row.val := by simp [Array.to_slice]
  have len : row.to_slice.val.length = 16 := by simp [Array.to_slice]
  obtain ⟨s0,a0,cut0,copy0,is0⟩ := front row.to_slice 8#usize (by rw [len]; decide)
  obtain ⟨s1,a1,cut1,copy1,is1⟩ := piece row.to_slice 8#usize 12#usize 4#usize rfl (by rw [len]; decide)
  obtain ⟨s2,a2,cut2,copy2,is2⟩ := piece row.to_slice 12#usize 16#usize 4#usize rfl (by rw [len]; decide)
  rw [full] at is0 is1 is2
  have cut0 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row {«end» := 8#usize} = ok s0 := cut0
  have cut1 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) row {start := 8#usize, «end» := 12#usize} = ok s1 := cut1
  have cut2 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) row {start := 12#usize, «end» := 16#usize} = ok s2 := cut2
  exact ⟨core.num.U64.from_le_bytes a0,core.num.U32.from_le_bytes a1,core.num.U32.from_le_bytes a2,
    by simp only [run,cut0,copy0,cut1,copy1,cut2,copy2,bind_ok,lift,core.result.Result.unwrap],
    by rw [Stub.word64 a0,is0]; rfl,by rw [Stub.word32 a1,is1]; rfl,by rw [Stub.word32 a2,is2]; rfl⟩

theorem small (r : Octets) (i n : Nat) : Stub.unsigned (Stub.field r i n) < 256 ^ n := by
  have bound : ∀ l : Octets, Stub.unsigned l < 256 ^ l.length := by
    intro l
    induction l with
    | nil => simp [Stub.unsigned]
    | cons b l ih =>
      have : b.val < 256 := by scalar_tac
      simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega
  refine Nat.lt_of_lt_of_le (bound _) (Nat.pow_le_pow_right (by decide) ?_)
  simp [Stub.field]

/-- `count` steps of a 32-bit stride never leave 64 bits. -/
theorem steps (c s : Std.U32) : ∃ p : Std.U64, core.convert.num.FromU64U32.from c * core.convert.num.FromU64U32.from s = ok p ∧
    Std.U64.wrapping_mul (core.convert.num.FromU64U32.from c) (core.convert.num.FromU64U32.from s) = p ∧ p.val = c.val * s.val := by
  have cv : (core.convert.num.FromU64U32.from c).val = c.val := by simp
  have sv : (core.convert.num.FromU64U32.from s).val = s.val := by simp
  have fit : c.val * s.val ≤ Std.U64.max := by
    have a : c.val ≤ 2^32-1 := by have := c.hBounds; scalar_tac
    have b : s.val ≤ 2^32-1 := by have := s.hBounds; scalar_tac
    have := Nat.mul_le_mul a b
    scalar_tac
  obtain ⟨p,mul,wmul,pv⟩ := Straight.times64 (core.convert.num.FromU64U32.from c) (core.convert.num.FromU64U32.from s) (by rw [cv,sv]; exact fit)
  exact ⟨p,mul,wmul,by rw [pv,cv,sv]⟩

/-- A row is complete exactly if its run has an address and its last one fits. -/
theorem complete_exact (row : Std.Array Std.U8 16#usize) : ∃ b, is_complete row = ok b ∧ (b = true ↔ Complete row.val) := by
  obtain ⟨a,c,s,go,av,cv,sv⟩ := run_read row
  unfold is_complete Complete
  rw [go]
  simp only [bind_ok,uncurry,← av,← cv,← sv]
  by_cases zero : c = 0#u32
  · subst zero; exact ⟨false,by simp,by simp⟩
  · have pos : c.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨d,sub,wsub,dv⟩ := Straight.minus32 c 1#u32 (by change 1 ≤ c.val; omega)
    have dv : d.val = c.val - 1 := dv
    obtain ⟨p,mul,wmul,pv⟩ := steps d s
    have ne : (c != 0#u32) = true := by simpa using zero
    simp only [ne,ite_true,sub,wsub,lift,bind_ok,mul,wmul]
    rcases Stub.add a p with ⟨over,big⟩ | ⟨z,sum,zv,fit⟩
    · refine ⟨false,by simp [over],?_⟩
      rw [pv,dv] at big
      simp only [Bool.false_eq_true,false_iff]; scalar_tac
    · refine ⟨true,by simp [sum],?_⟩
      rw [pv,dv] at fit
      simp only [true_iff]
      exact ⟨pos,by scalar_tac⟩

/-- The first `c` values start at `a` and have the stride `s`. -/
def Regular (l : List Std.U64) (a c s : Nat) : Prop := ∀ i < c, ∃ v, l[i]? = some v ∧ v.val = a + i * s

theorem Regular.fits {l : List Std.U64} {a c s : Nat} (h : Regular l a c s) : c ≤ l.length := by
  by_contra no
  obtain ⟨v,at_,-⟩ := h l.length (by omega)
  simp at at_

private theorem wide32 (c : Std.U32) : (UScalar.cast .Usize c).val = c.val := by
  have fit := c.hBounds
  simp only [UScalarTy.U32_numBits_eq] at fit
  rw [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq]
  refine Nat.mod_eq_of_lt ?_
  rcases System.Platform.numBits_eq with w | w <;> rw [w] <;> omega

private theorem run_loop (l : Slice Std.U64) (a : Std.U64) (s : Std.U32) : ∀ (left : Nat) (c : Std.U32), c.val + left = l.val.length →
    0 < c.val → Regular l.val a.val c.val s.val →
    ∃ c' : Std.U32, first_run_loop l a s c = ok c' ∧ 0 < c'.val ∧ Regular l.val a.val c'.val s.val := by
  intro left
  induction left with
  | zero =>
    intro c all pos is
    have : ¬ (UScalar.cast .Usize c) < Slice.len l := by
      change ¬ (UScalar.cast .Usize c).val < (Slice.len l).val
      rw [wide32]; simp; omega
    have body : first_run_loop.body l a s c = ok (ControlFlow.done c) := by
      simp only [first_run_loop.body,lift,bind_ok,this,ite_false]
      split_ifs <;> rfl
    refine ⟨c,?_,pos,is⟩
    unfold first_run_loop
    rw [loop.eq_def]
    simp only [body,bind_ok]
  | succ left ih =>
    intro c all pos is
    by_cases full : c < core.num.U32.MAX
    case neg =>
      have body : first_run_loop.body l a s c = ok (ControlFlow.done c) := by simp only [first_run_loop.body,full,ite_false]
      refine ⟨c,?_,pos,is⟩
      unfold first_run_loop
      rw [loop.eq_def]
      simp only [body,bind_ok]
    have inside : (UScalar.cast .Usize c) < Slice.len l := by
      change (UScalar.cast .Usize c).val < (Slice.len l).val
      rw [wide32]; simp; omega
    have inside' : c.val < l.val.length := by omega
    obtain ⟨p,mul,wmul,pv⟩ := steps c s
    have look : Slice.index_usize l (UScalar.cast .Usize c) = ok l.val[c.val] := by simp [Slice.index_usize,wide32,inside']
    have equal (x y : Std.U64) : core.option.PartialEqOption.eq core.cmp.PartialEqU64 (some x) (some y) = ok (decide (x = y)) := by
      simp [core.option.PartialEqOption.eq]
    have stop (o : Option Std.U64) (sum : U64.checked_add a p = o) (no : o ≠ some l.val[c.val]) :
        first_run_loop.body l a s c = ok (ControlFlow.done c) := by
      have : core.option.PartialEqOption.eq core.cmp.PartialEqU64 o (some l.val[c.val]) = ok false := by
        cases o with
        | none => rfl
        | some z => rw [equal]; simpa using no
      simp only [first_run_loop.body,full,lift,inside,mul,wmul,look,sum,this,bind_ok,ite_true,Bool.false_eq_true,ite_false]
    by_cases next : U64.checked_add a p = some l.val[c.val]
    · obtain ⟨d,inc,winc,dv⟩ := Straight.plus32 c 1#u32 (by
        have : c.val < Std.U32.max := by
          have : c.val < Std.U32.rMax := by have : c.val < core.num.U32.MAX.val := full; simpa [core.num.U32.MAX] using this
          rw [show Std.U32.max = Std.U32.rMax by simp [Std.U32.rMax,Std.U32.max,Std.U32.numBits]]; exact this
        change c.val + 1 ≤ _; omega)
      have dv : d.val = c.val + 1 := dv
      have body : first_run_loop.body l a s c = ok (cont d) := by
        simp only [first_run_loop.body,full,lift,inside,mul,wmul,look,next,equal,inc,winc,bind_ok,ite_true,decide_true]
      obtain ⟨c',go,pos',is'⟩ := ih d (by omega) (by omega) (fun i h => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < c.val + 1 by omega) with h | rfl
        · exact is i h
        · refine ⟨_,List.getElem?_eq_getElem inside',?_⟩
          rcases Stub.add a p with ⟨over,-⟩ | ⟨z,sum,zv,-⟩
          · rw [over] at next; cases next
          · rw [sum] at next; cases next; omega)
      refine ⟨c',?_,pos',is'⟩
      unfold first_run_loop
      rw [loop.eq_def]
      simp only [body,bind_ok]
      exact go
    · refine ⟨c,?_,pos,is⟩
      unfold first_run_loop
      rw [loop.eq_def]
      simp only [stop _ rfl next,bind_ok]

/-- The first run of increasing addresses has at least one of them, and one stride. -/
theorem first_run_exact (l : Slice Std.U64) (a : Std.U64) (t : List Std.U64) (is : l.val = a :: t) (up : l.val.Pairwise fun a b => a.val < b.val) :
    ∃ c s, first_run l = ok (c,s) ∧ 0 < c.val ∧ Regular l.val a.val c.val s.val := by
  have head : Slice.index_usize l 0#usize = ok a := by simp [Slice.index_usize,is]
  have one (s : Nat) : Regular l.val a.val 1 s := fun i h => ⟨a,by simp [is,show i = 0 by omega],by simp [show i = 0 by omega]⟩
  have go (s : Std.U32) := run_loop l a s (l.val.length - 1) 1#u32 (by simp [is]; omega) (by simp) (one _)
  unfold first_run
  rw [head]
  cases t with
  | nil =>
    have none_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) l 1#usize = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,is]
    obtain ⟨c,run,rest⟩ := go 0#u32
    exact ⟨c,0#u32,by simp [none_,run],rest⟩
  | cons b t =>
    have second : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) l 1#usize = ok (some b) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,is]
    have less : a.val < b.val := by rw [is] at up; exact (List.pairwise_cons.mp up).1 b (List.mem_cons_self ..)
    obtain ⟨d,sub,wsub,-⟩ := Straight.minus64 b a (by omega)
    obtain ⟨r,conv⟩ : ∃ r, core.convert.num.TryFromU32U64.try_from d = ok r := by
      unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
      split <;> exact ⟨_,rfl⟩
    obtain ⟨c,run,rest⟩ := go (core.result.Result.unwrap_or r 0#u32)
    exact ⟨c,_,by simp [second,sub,wsub,conv,run,lift],rest⟩

theorem addresses_append {a b : Octets} (n : Nat) (h : a.length = 16 * n) : addresses (a ++ b) = addresses a ++ addresses b := by
  rw [addresses,rows_append n h,List.flatMap_append]; rfl

/-- The row of a run. -/
theorem row_fields {a c s : Octets} (ha : a.length = 8) (hc : c.length = 4) (hs : s.length = 4) :
    first (a ++ (c ++ s)) = Stub.unsigned a ∧ many (a ++ (c ++ s)) = Stub.unsigned c ∧ stride (a ++ (c ++ s)) = Stub.unsigned s := by
  have whole (l : Octets) (n : Nat) (h : l.length = n) : Stub.field l 0 n = l := by
    rw [Stub.field,List.drop_zero,List.take_of_length_le (by omega)]
  refine ⟨?_,?_,?_⟩
  · rw [first,field_left (by omega),whole a 8 ha]
  · rw [many,field_right (by omega),field_left (by omega),ha,Nat.sub_self,whole c 4 hc]
  · rw [stride,field_right (by omega),field_right (by omega),ha,hc,whole s 4 hs]

private theorem encode_loop (l : Slice Std.U64) (up : l.val.Pairwise fun a b => a.val < b.val) (room : 16 * l.val.length ≤ Std.Usize.max) :
    ∀ (left : Nat) (at_ : Std.Usize) (bytes : alloc.vec.Vec Std.U8) (n : Nat), at_.val + left = l.val.length →
      bytes.val.length = 16 * n → n ≤ at_.val → addresses bytes.val = (l.val.take at_.val).map (·.val) → (∀ x ∈ rows bytes.val, Complete x) →
      ∃ r, SelectorRefs.from_increasing_loop l bytes at_ = ok r ∧ r.val.length % 16 = 0 ∧ addresses r.val = l.val.map (·.val) ∧ ∀ x ∈ rows r.val, Complete x := by
  intro left
  induction left using Nat.strongRecOn with
  | ind left ih =>
    intro at_ bytes n all size few so_far complete
    by_cases ends : left = 0
    · have body : SelectorRefs.from_increasing_loop.body l bytes at_ = ok (ControlFlow.done bytes) := by
        have : ¬ at_ < Slice.len l := by change ¬ at_.val < (Slice.len l).val; simp; omega
        simp only [SelectorRefs.from_increasing_loop.body,this,ite_false]
      refine ⟨bytes,?_,by omega,by rw [so_far,List.take_of_length_le (by omega)],complete⟩
      unfold SelectorRefs.from_increasing_loop
      rw [loop.eq_def]
      simp only [body,bind_ok]
    · have inside : at_.val < l.val.length := by omega
      have more : at_ < Slice.len l := by change at_.val < (Slice.len l).val; simpa using inside
      obtain ⟨rest,cut,rv⟩ : ∃ rest : Slice Std.U64, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) l {start := at_} = ok rest ∧
          rest.val = l.val.drop at_.val := by
        refine ⟨l.drop at_,?_,by simp⟩
        simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,Nat.le_of_lt inside]
      obtain ⟨c,s,run_,pos,regular⟩ := first_run_exact rest l.val[at_.val] (l.val.drop (at_.val+1))
        (by rw [rv]; exact List.drop_eq_getElem_cons inside) (by rw [rv]; exact up.sublist (List.drop_sublist ..))
      rw [rv] at regular
      have fit := regular.fits
      rw [List.length_drop] at fit
      have look : Slice.index_usize l at_ = ok l.val[at_.val] := by simp [Slice.index_usize,inside]; rfl
      obtain ⟨a8,av⟩ := bytes64 l.val[at_.val]
      obtain ⟨c4,cv⟩ := bytes32 c
      obtain ⟨s4,sv⟩ := bytes32 s
      obtain ⟨b1,go1,is1⟩ := push bytes _ (by rw [a8]; omega)
      obtain ⟨b2,go2,is2⟩ := push b1 _ (by rw [c4,is1,List.length_append,a8]; omega)
      obtain ⟨b3,go3,is3⟩ := push b2 _ (by rw [s4,is2,is1,List.length_append,List.length_append,a8,c4]; omega)
      obtain ⟨next,add,wadd,nv⟩ := Straight.plusSize at_ (UScalar.cast .Usize c) (by rw [wide32]; omega)
      rw [wide32] at nv
      have body : SelectorRefs.from_increasing_loop.body l bytes at_ = ok (cont (b3,next)) := by
        simp only [SelectorRefs.from_increasing_loop.body,more,ite_true,cut,run_,look,lift,bind_ok,uncurry,go1,go2,go3,add,wadd]
      obtain ⟨f,m,t⟩ := row_fields a8 c4 s4
      rw [av] at f; rw [cv] at m; rw [sv] at t
      have value : b3.val = bytes.val ++ ((Array.to_slice (core.num.U64.to_le_bytes l.val[at_.val])).val ++
          ((Array.to_slice (core.num.U32.to_le_bytes c)).val ++ (Array.to_slice (core.num.U32.to_le_bytes s)).val)) := by
        rw [is3,is2,is1,List.append_assoc,List.append_assoc]
      have r16 := congrArg (fun k => k) (show ((Array.to_slice (core.num.U64.to_le_bytes l.val[at_.val])).val ++
          ((Array.to_slice (core.num.U32.to_le_bytes c)).val ++ (Array.to_slice (core.num.U32.to_le_bytes s)).val)).length = 16 by
        rw [List.length_append,List.length_append,a8,c4,s4])
      generalize ((Array.to_slice (core.num.U64.to_le_bytes l.val[at_.val])).val ++
          ((Array.to_slice (core.num.U32.to_le_bytes c)).val ++ (Array.to_slice (core.num.U32.to_le_bytes s)).val)) = row at *
      have spread : expand row = ((l.val.drop at_.val).take c.val).map (·.val) := by
        apply List.ext_getElem?
        intro i
        rw [expand,f,m,t]
        by_cases h : i < c.val
        · obtain ⟨v,at_v,is⟩ := regular i h
          rw [List.getElem?_drop] at at_v
          simp [h,at_v,is]
        · simp [h]
      refine (ih (left - c.val) (by omega) next b3 (n+1) (by omega) ?_ (by omega) ?_ ?_).imp fun r h => ⟨?_,h.2⟩
      · rw [value,List.length_append,r16]; omega
      · rw [value,addresses_append n size,so_far,nv,List.take_add,List.map_append]
        congr 1
        rw [addresses,rows_one r16,List.flatMap_singleton,spread]
      · intro x h
        rw [value,rows_append n size,rows_one r16] at h
        rcases List.mem_append.mp h with h | h
        · exact complete x h
        · rw [List.mem_singleton.mp h]
          obtain ⟨v,-,is⟩ := regular (c.val-1) (by omega)
          refine ⟨by rw [m]; omega,?_⟩
          rw [f,m,t,← is]
          exact v.hBounds
      · unfold SelectorRefs.from_increasing_loop
        rw [loop.eq_def]
        simp only [body,bind_ok]
        exact h.1

/-- Encoding increasing addresses keeps every one of them, in complete runs. -/
theorem from_increasing_exact (l : Slice Std.U64) (up : l.val.Pairwise fun a b => a.val < b.val) (room : 16 * l.val.length ≤ Std.Usize.max) :
    ∃ r, SelectorRefs.from_increasing l = ok r ∧ r.val.length % 16 = 0 ∧ addresses r.val = l.val.map (·.val) ∧ ∀ x ∈ rows r.val, Complete x := by
  obtain ⟨r,go,rest⟩ := encode_loop l up room l.val.length 0#usize (alloc.vec.Vec.new Std.U8) 0 (by simp) (by simp) (Nat.le_refl _)
    (by simp [addresses,rows_short (l := [])]) (by simp [rows_short (l := [])])
  exact ⟨r,by simp [SelectorRefs.from_increasing,go],rest⟩

/-- What a table of runs says: complete rows, whose addresses increase and are the ones of `xs`. -/
structure Lists (r : SelectorRefs) (xs : List Std.U64) : Prop where
  whole : r.val.length % 16 = 0
  complete : ∀ x ∈ rows r.val, Complete x
  increasing : (addresses r.val).Pairwise (· < ·)
  same : ∀ a, a ∈ addresses r.val ↔ ∃ x ∈ xs, x.val = a

/-- For any addresses in any order, the table lists each of them once, in increasing order. -/
theorem from_values_exact {I : Type} (it : Iterator I Std.U64) (i : I) (xs : List Std.U64) (yields : it.Yields i xs)
    (room : 16 * xs.length ≤ Std.Usize.max) : ∃ r, SelectorRefs.from_values it i = ok r ∧ Lists r xs := by
  obtain ⟨v,collect,vv⟩ := yields.collect (by omega)
  obtain ⟨s,sort,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_u64.spec (alloc.vec.Vec.deref_mut v).1)
  have source : (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl
  have back : ((alloc.vec.Vec.deref_mut v).2 s).val = s.val := rfl
  rw [source,vv] at perm
  have : Std.Antisymm (fun a b : Std.U64 => a.val ≤ b.val) := ⟨fun a b h k => UScalar.eq_of_val_eq (Nat.le_antisymm h k)⟩
  obtain ⟨u,unique,uv⟩ := Straight.result (alloc.vec.Vec.dedup_sorted core.cmp.PartialEqU64 (fun a b => by simp)
    (fun a b => a.val ≤ b.val) ((alloc.vec.Vec.deref_mut v).2 s) (by rw [back]; exact order))
  rw [back] at uv
  have up : u.val.Pairwise fun a b => a.val < b.val := by
    rw [uv]
    have sorted := order.sublist (List.dedup_sublist s.val)
    refine (sorted.and (List.nodup_dedup s.val)).imp fun {a b} h => ?_
    have : a.val ≠ b.val := fun e => h.2 (UScalar.eq_of_val_eq e)
    omega
  have small : u.val.length ≤ xs.length := by rw [uv,← perm.length_eq]; exact (List.dedup_sublist _).length_le
  have list : u.deref.val = u.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨r,encode,whole,all,complete⟩ := from_increasing_exact u.deref (by rw [list]; exact up) (by rw [list]; omega)
  rw [list] at all
  refine ⟨r,?_,whole,complete,by rw [all]; exact List.pairwise_map.mpr up,fun a => ?_⟩
  · unfold SelectorRefs.from_values
    simp only [collect,bind_ok,lift,uncurry,sort,unique]
    exact encode
  · rw [all,List.mem_map,uv]
    simp only [List.mem_dedup,perm.mem_iff]

/-- The rows of a slice as arrays. -/
theorem chunked (b : Slice Std.U8) : ∃ (rs : Slice (Std.Array Std.U8 16#usize)) (t : Slice Std.U8), core.slice.Slice.as_chunks 16#usize b = ok (rs,t) ∧
    rs.val.map (·.val) = rows b.val ∧ t.val.length = b.val.length % 16 := by
  have listed : ∀ (n : Nat) (l : Octets), l.length / 16 = n → rows l = List.ofFn fun i : Fin n => (l.drop (i.val*16)).take 16 := by
    intro n
    induction n with
    | zero => intro l h; rw [rows_short (by omega)]; simp
    | succ n ih =>
      intro l h
      rw [rows,ite_eq_right (by omega),ih _ (by rw [List.length_drop]; omega),List.ofFn_succ]
      simp only [Fin.val_zero,Nat.zero_mul,List.drop_zero,Fin.val_succ,List.drop_drop]
      congr 2; funext i; congr 2; omega
  unfold core.slice.Slice.as_chunks
  have : ¬ (16#usize : Std.Usize).val = 0 := by decide
  rw [ite_eq_right this]
  refine ⟨_,_,rfl,?_,?_⟩
  · rw [listed _ _ rfl]
    simp only [Slice.from_val,List.map_ofFn]
    congr 1; funext i; simp
  · simp only [Slice.from_val,List.length_drop]
    change _ - _ / 16 * 16 = _
    omega

/-- A table is accepted exactly if it has whole rows and every run is complete. -/
theorem parse_exact (b : Slice Std.U8) : ∃ r, Runs.parse b = ok r ∧
    (r.isSome ↔ b.val.length % 16 = 0 ∧ ∀ x ∈ rows b.val, Complete x) ∧ ∀ rs, r = some rs → rs.val.map (·.val) = rows b.val := by
  obtain ⟨rs,t,cut,rv,tv⟩ := chunked b
  have key : ∃ k : Std.Array Std.U8 16#usize → Bool, ∀ x, is_complete x = ok (k x) ∧ (k x = true ↔ Complete x.val) :=
    ⟨fun x => (complete_exact x).choose,fun x => (complete_exact x).choose_spec⟩
  obtain ⟨k,kv⟩ := key
  have all := core.slice.iter.IteratorSliceIter.all_eq bald_macho_incr_slots_state.P.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU816Bool
    is_complete k (fun x => by
      simp only [bald_macho_incr_slots_state.P.Insts.CoreOpsFunctionFnMutTupleShared0ArrayU816Bool.call_mut,(kv x).1,bind_ok]) rs 0
  have every : rs.val.all k = true ↔ ∀ x ∈ rows b.val, Complete x := by
    rw [← rv]
    simp only [List.all_eq_true,List.forall_mem_map,kv]
  unfold Runs.parse
  simp only [cut,bind_ok,uncurry,core.slice.Slice.is_empty,core.slice.Slice.iter]
  by_cases whole : b.val.length % 16 = 0
  · have none_ : t.val.length = 0 := by omega
    simp only [List.drop_zero] at all
    refine ⟨if rs.val.all k then some rs else none,?_,?_,?_⟩
    · simp only [none_,all,bind_ok,decide_true,ite_true]
      cases rs.val.all k <;> simp [core.bool.Bool.then_some]
    · rw [← every]; cases rs.val.all k <;> simp [whole]
    · intro r h
      split_ifs at h
      cases h; exact rv
  · have some_ : ¬ t.val.length = 0 := by omega
    exact ⟨none,by simp [some_,core.bool.Bool.then_some],by simp [whole],by simp⟩

/-- The iterator over a table. -/
def values : Iterator Values Std.U64 := {next := Values.Insts.CoreIterTraitsIteratorIteratorU64.next}

private abbrev next_body := Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop.body

private theorem step (rs : Slice (Std.Array Std.U8 16#usize)) (j j' : Std.Usize) (k k' : Std.U32) (o : Option Std.U64)
    (body : next_body rs j k = ok (ControlFlow.done (o,j',k'))) : values.next ⟨rs,j,k⟩ = ok (o,⟨rs,j',k'⟩) := by
  change Values.Insts.CoreIterTraitsIteratorIteratorU64.next _ = _
  unfold Values.Insts.CoreIterTraitsIteratorIteratorU64.next Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop
  rw [loop.eq_def]
  simp only [body,bind_ok,uncurry]

private theorem skip (rs : Slice (Std.Array Std.U8 16#usize)) (j j' : Std.Usize) (k k' : Std.U32)
    (body : next_body rs j k = ok (cont (j',k'))) : values.next ⟨rs,j,k⟩ = values.next ⟨rs,j',k'⟩ := by
  change Values.Insts.CoreIterTraitsIteratorIteratorU64.next _ = Values.Insts.CoreIterTraitsIteratorIteratorU64.next _
  unfold Values.Insts.CoreIterTraitsIteratorIteratorU64.next Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop
  conv_lhs => rw [loop.eq_def]
  simp only [body,bind_ok]

private theorem from_row (rs : Slice (Std.Array Std.U8 16#usize)) (complete : ∀ x ∈ rs.val, Complete x.val) :
    ∀ (left : Nat) (j : Std.Usize), j.val + left = rs.val.length →
      ∃ xs, values.Yields ⟨rs,j,0#u32⟩ xs ∧ xs.map (·.val) = ((rs.val.drop j.val).map (·.val)).flatMap expand := by
  intro left
  induction left with
  | zero =>
    intro j all
    have body : next_body rs j 0#u32 = ok (ControlFlow.done (none,j,0#u32)) := by
      have : ¬ j < Slice.len rs := by change ¬ j.val < (Slice.len rs).val; simp; omega
      simp only [Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop.body,this,ite_false]
    exact ⟨[],.nil (step _ _ _ _ _ _ body),by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
  | succ left ih =>
    intro j all
    have inside : j.val < rs.val.length := by omega
    have more : j < Slice.len rs := by change j.val < (Slice.len rs).val; simpa using inside
    have cap := rs.property
    obtain ⟨n,add,wadd,nv⟩ := Straight.plusSize j 1#usize (by change _ + 1 ≤ _; omega)
    have nv : n.val = j.val + 1 := nv
    obtain ⟨ys,tail,yv⟩ := ih n (by omega)
    have look : Slice.index_usize rs j = ok rs.val[j.val] := by simp [Slice.index_usize,inside]; rfl
    obtain ⟨a,c,s,read,av,cv,sv⟩ := run_read rs.val[j.val]
    obtain ⟨some_,fit⟩ := complete _ (List.getElem_mem inside)
    have fit : a.val + (c.val-1) * s.val < 2^64 := by rw [av,cv,sv]; exact fit
    have spread : expand rs.val[j.val].val = (List.range c.val).map fun i => a.val + i * s.val := by rw [av,cv,sv]; rfl
    have within : ∀ (m : Nat) (k : Std.U32), k.val + m = c.val →
        ∃ zs, values.Yields ⟨rs,j,k⟩ (zs ++ ys) ∧ zs.map (·.val) = (List.range' k.val m).map fun i => a.val + i * s.val := by
      intro m
      induction m with
      | zero =>
        intro k at_
        have body : next_body rs j k = ok (cont (n,0#u32)) := by
          have : ¬ k < c := by change ¬ k.val < c.val; omega
          simp only [Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop.body,more,ite_true,look,bind_ok,read,uncurry,this,ite_false,add,wadd,lift]
        exact ⟨[],tail.same (skip _ _ _ _ _ body),rfl⟩
      | succ m go =>
        intro k at_
        have less : k < c := by change k.val < c.val; omega
        obtain ⟨p,mul,wmul,pv⟩ := steps k s
        have low : k.val * s.val ≤ (c.val-1) * s.val := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨v,sum,wsum,vv⟩ := Straight.plus64 a p (by rw [pv]; scalar_tac)
        obtain ⟨k',inc,winc,kv⟩ := Straight.plus32 k 1#u32 (by have := c.hBounds; change k.val + 1 ≤ _; scalar_tac)
        have kv : k'.val = k.val + 1 := kv
        have body : next_body rs j k = ok (ControlFlow.done (some v,j,k')) := by
          simp only [Values.Insts.CoreIterTraitsIteratorIteratorU64.next_loop.body,more,ite_true,look,bind_ok,read,uncurry,less,lift,mul,wmul,sum,wsum,inc,winc]
        obtain ⟨zs,rest,zv⟩ := go k' (by omega)
        refine ⟨v :: zs,.cons (step _ _ _ _ _ _ body) rest,?_⟩
        rw [List.map_cons,zv,List.range'_succ,List.map_cons,vv,pv,kv]
    obtain ⟨zs,run_,zv⟩ := within c.val 0#u32 (by simp)
    refine ⟨zs ++ ys,run_,?_⟩
    rw [List.map_append,zv,yv,nv,List.drop_eq_getElem_cons inside,List.map_cons,List.flatMap_cons]
    refine congrArg (· ++ _) ?_
    refine Eq.trans ?_ spread.symm
    rw [List.range_eq_range']
    rfl

/-- It gives every address of complete runs, in order. -/
theorem values_exact (rs : Slice (Std.Array Std.U8 16#usize)) (complete : ∀ x ∈ rs.val, Complete x.val) :
    ∃ xs, values.Yields ⟨rs,0#usize,0#u32⟩ xs ∧ xs.map (·.val) = (rs.val.map (·.val)).flatMap expand :=
  from_row rs complete rs.val.length 0#usize (by simp)

#print axioms from_values_exact
#print axioms parse_exact
#print axioms values_exact
end MachoSelectorRuns
