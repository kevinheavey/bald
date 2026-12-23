import MachoChainTable
import MachoChainFormat

/-! The whole table that `write_table` makes. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le record)
open MachoLink.Tables.Chain (Import importFields importSize)
open MachoOctets (octets step)
open bald_macho_chain_encoding bald_macho_chain_encoding.imports
namespace MachoChainWhole
open MachoChainRecord MachoChainTable MachoChainImports
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The records of imports whose names start at the given places. -/
def importBytes (k : Nat) : List (Nat × Import) → CoreLink.Result (List UInt8)
  | [] => .ok []
  | (place,i) :: r => do
    let l ← importFields k place i
    let here ← record l
    return here ++ (← importBytes k r)

theorem importBytes_length {k : Nat} (known : k = 1 ∨ k = 2 ∨ k = 3) :
    ∀ {l : List (Nat × Import)} {m}, importBytes k l = .ok m → m.length = importSize k * l.length
  | [], m, h => by simp only [importBytes,Except.ok.injEq] at h; simp [← h]
  | (place,i) :: r, m, h => by
    simp only [importBytes,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨f,hf,here,hr,rest,ht,rfl⟩ := h
    have a := MachoLink.Tables.record_length hr
    have b := importBytes_length known ht
    rw [List.length_append,b,a,List.length_cons,Nat.mul_succ]
    rcases known with rfl | rfl | rfl <;>
      simp only [importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok] at hf <;>
      obtain ⟨_,_,_,_,rfl⟩ := hf <;> simp [importSize] <;> omega

theorem known (f : ImportFormat) : kind f = 1 ∨ kind f = 2 ∨ kind f = 3 := by cases f <;> simp [kind]

/-- What the rows say, with the places of their names. -/
def places (rows : List ImportRow) (named : List Import) : List (Nat × Import) :=
  (rows.map fun r => r.name_offset.val).zip named

private theorem next_some {α} {s : Slice α} {n : Nat} {x : α} {rest : List α} (h : s.val.drop n = x :: rest) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (some x,⟨s,n+1⟩) ∧ s.val.drop (n+1) = rest := by
  have less : n < s.val.length := by
    have := congrArg List.length h
    simp at this; omega
  rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
  refine ⟨?_,h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next,less]; exact h.1

private theorem next_none {α} {s : Slice α} {n : Nat} (h : s.val.drop n = []) :
    core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok (none,⟨s,n⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

private theorem fields_loop (s : Slice Std.U32) : ∀ (rest : List Std.U32) (n : Nat) (out r : Buffer), s.val.drop n = rest →
    table.put_fields_loop ⟨s,n⟩ out = ok r → octets r.val = octets out.val ++ raw (rest.map fun x => (4,x.val))
  | [], n, out, r, h, run => by
    rw [table.put_fields_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_fields_loop.body ⟨s,n⟩ out = _ at turn
    simp only [table.put_fields_loop.body,next_none h,bind_ok,uncurry_apply_pair,ok.injEq] at turn
    subst turn
    obtain rfl : out = r := by simpa using run
    simp [raw]
  | x :: rest, n, out, r, h, run => by
    obtain ⟨next,h⟩ := next_some h
    rw [table.put_fields_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_fields_loop.body ⟨s,n⟩ out = _ at turn
    simp only [table.put_fields_loop.body,next,bind_ok,uncurry_apply_pair,lift] at turn
    obtain ⟨o,h1,turn⟩ := step turn
    obtain rfl : .cont (⟨s,n+1⟩,o) = c := by simpa using turn
    rw [fields_loop s rest (n+1) o r h run,append32 h1]
    simp [raw]

theorem put_fields {s : Slice Std.U32} {out r : Buffer} (run : table.put_fields out s = ok r) :
    octets r.val = octets out.val ++ raw (s.val.map fun x => (4,x.val)) :=
  fields_loop s s.val 0 out r rfl (by simpa [table.put_fields,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run)

private theorem rows_loop {f : ImportFormat} (rows : Slice ImportRow) :
    ∀ (rest : List ImportRow) (named : List Import) (n : Nat) (out r : Buffer), rows.val.drop n = rest →
      List.Forall₂ (fun row i => Says row i ∧ Holds (kind f) row.name_offset.val i) rest named →
      out.val.length + importSize (kind f) * rest.length ≤ Std.Usize.max →
      table.put_imports_loop ⟨rows,n⟩ out f = ok r →
      ∃ m, importBytes (kind f) (places rest named) = .ok m ∧ octets r.val = octets out.val ++ m
  | [], _, n, out, r, h, .nil, _, run => by
    have last : rows.val.length ≤ n := List.drop_eq_nil_iff.mp h
    have next : core.slice.iter.IteratorSliceIter.next (⟨rows,n⟩ : core.slice.iter.Iter ImportRow) = ok (none,⟨rows,n⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr last]
    rw [table.put_imports_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_imports_loop.body f ⟨rows,n⟩ out = _ at turn
    simp only [table.put_imports_loop.body,next,bind_ok,uncurry_apply_pair,ok.injEq] at turn
    subst turn
    obtain rfl : out = r := by simpa using run
    exact ⟨[],rfl,by simp⟩
  | x :: rest, i :: named, n, out, r, h, .cons ⟨same,fields,holds⟩ all, room, run => by
    have less : n < rows.val.length := by
      have := congrArg List.length h
      simp at this; omega
    rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
    have next : core.slice.iter.IteratorSliceIter.next (⟨rows,n⟩ : core.slice.iter.Iter ImportRow) =
        ok (some x,⟨rows,n+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,less]; exact h.1
    rw [table.put_imports_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_imports_loop.body f ⟨rows,n⟩ out = _ at turn
    simp only [table.put_imports_loop.body,next,bind_ok,uncurry_apply_pair] at turn
    rw [List.length_cons,Nat.mul_succ] at room
    obtain ⟨o,here,wrote,rec,is⟩ := put out f x i same holds (by omega)
    rw [wrote,bind_ok] at turn
    obtain rfl : .cont (⟨rows,n+1⟩,o) = c := by simpa using turn
    have one : importBytes (kind f) [(x.name_offset.val,i)] = .ok here := by
      simp only [importBytes,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
      exact ⟨_,holds,_,rec,_,rfl,by simp⟩
    have long := importBytes_length (known f) one
    have size : o.val.length = out.val.length + importSize (kind f) := by
      have := congrArg List.length is
      simpa [long] using this
    obtain ⟨m,later,is'⟩ := rows_loop rows rest named (n+1) o r h.2 all (by omega) run
    refine ⟨here ++ m,?_,by rw [is',is,List.append_assoc]⟩
    simp only [places,List.map_cons,List.zip_cons_cons,importBytes,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
    exact ⟨_,holds,_,rec,_,later,rfl⟩

/-- The records that `put_imports` appends are the reference's. -/
theorem put_imports {f : ImportFormat} {rows : Slice ImportRow} {named : List Import} {out r : Buffer}
    (all : List.Forall₂ (fun row i => Says row i ∧ Holds (kind f) row.name_offset.val i) rows.val named)
    (room : out.val.length + importSize (kind f) * rows.val.length ≤ Std.Usize.max)
    (run : table.put_imports out f rows = ok r) :
    ∃ m, importBytes (kind f) (places rows.val named) = .ok m ∧ octets r.val = octets out.val ++ m :=
  rows_loop rows rows.val named 0 out r rfl all room
    (by simpa [table.put_imports,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run)

theorem lay_bound (size format : Nat) : ∀ (r : List (Nat × List Nat)) (at_ : Nat), (∀ x ∈ r, x.2.length < 2 ^ 16) →
    (lay size format at_ r).2.length ≤ r.length*131136
  | [], _, _ => by simp [lay]
  | (o,starts) :: r, at_, few => by
    have here := few _ (List.mem_cons_self ..)
    have later : ∀ x ∈ r, x.2.length < 2 ^ 16 := fun x h => few x (List.mem_cons_of_mem _ h)
    rw [List.length_cons,Nat.succ_mul,lay]
    split
    · exact Nat.le_trans (lay_bound size format r at_ later) (Nat.le_add_right ..)
    · simp only [List.length_append]
      have := lay_bound size format r (at_+(info size format o starts).length) later
      have e := info_length size format o starts
      simp only at here
      omega

theorem starts_length (size format : Nat) (l : List (Nat × List Nat)) :
    (starts size format l).length = width l.length + (lay size format (width l.length) l).2.length := by
  have := MachoLink.Tables.many_size 4 (lay size format (width l.length) l).1
  simp only [starts,List.length_append,raw_length,List.map_cons,List.sum_cons,this,lay_length,List.length_replicate]
  unfold width; omega

/-- The bytes of a table: its header, the segments, the imports, the names. -/
def laid (kind count : Nat) (starts imports names : List UInt8) : List UInt8 :=
  raw [(4,0),(4,32),(4,32+starts.length),(4,32+starts.length+imports.length),(4,count),(4,kind),(4,0),(4,0)] ++
    starts ++ imports ++ names ++ pad (32+starts.length+imports.length+names.length)

def size_ : ImportFormat → Std.Usize
  | .Plain => 4#usize
  | .Addend => 8#usize
  | .Wide => 16#usize

theorem width_run (g : ImportFormat) : g.width = ok (size_ g) ∧ (size_ g).val = importSize (kind g) := by
  cases g <;> exact ⟨rfl,rfl⟩

def code : ImportFormat → Std.U32
  | .Plain => 1#u32
  | .Addend => 2#u32
  | .Wide => 3#u32

theorem raw_run (g : ImportFormat) : g.raw = ok (code g) ∧ (code g).val = kind g := by
  cases g <;> simp [ImportFormat.raw,code,kind,DYLD_CHAINED_IMPORT,DYLD_CHAINED_IMPORT_ADDEND,DYLD_CHAINED_IMPORT_ADDEND64]

theorem product {a b : Std.Usize} (small : a.val * b.val < 2 ^ 32) :
    (∃ z, a * b = ok z ∧ z.val = a.val * b.val) ∧ (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  have big : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def]
    exact Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega)
  constructor
  · obtain ⟨z,h,e⟩ := Straight.result (Std.Usize.mul_spec (x := a) (y := b) (by scalar_tac))
    exact ⟨z,h,e⟩
  · rw [Std.Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by omega)]

/-- What `write_table` does once it knows the positions `a` and `b`. -/
private def finish (g : ImportFormat) (a b : Std.Usize) (s : Buffer) (rows : Slice ImportRow) (names : Slice Std.U8) :
    Result (Option Buffer) := do
  let out1 ← table.put_fields (alloc.vec.Vec.new Std.U8) (Array.to_slice (Array.make 8#usize
    [0#u32,32#u32,UScalar.cast .U32 a,UScalar.cast .U32 b,UScalar.cast .U32 (Slice.len rows),code g,0#u32,0#u32]))
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 (alloc.vec.Vec.deref s)
  let out3 ← table.put_imports out2 g rows
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 names
  let n ← core.num.Usize.next_multiple_of (alloc.vec.Vec.len out4) 8#usize
  let out5 ← alloc.vec.Vec.resize core.clone.CloneU8 out4 n 0#u8
  ok (some out5)

/-- `write_table` makes a table in the narrowest format that holds the imports. -/
theorem write_table {size format : Std.U16} {segs : Slice SegmentSpan} {pages1 : Slice (alloc.vec.Vec Std.U16)}
    {rows : Slice ImportRow} {names : Slice Std.U8} {out : Buffer} {named : List Import}
    (each : segs.val.length = pages1.val.length) (many : segs.val.length ≤ 2 ^ 13)
    (few : ∀ p ∈ pages1.val, p.val.length < 2 ^ 16) (small : rows.val.length ≤ 2 ^ 24)
    (same : List.Forall₂ (fun row i => Says row i ∧ Holds 3 row.name_offset.val i) rows.val named)
    (run : bald_macho_chain_encoding.table.write_table size format segs pages1 rows names = ok (some out)) :
    ∃ g m, importBytes (kind g) (places rows.val named) = .ok m ∧
      (∀ h, List.Forall₂ (fun row i => Holds (kind h) row.name_offset.val i) rows.val named → kind g ≤ kind h) ∧
      octets out.val = laid (kind g) rows.val.length
        (starts size.val format.val ((segs.val.zip pages1.val).map seen)) m (octets names.val) := by
  obtain ⟨g,widened,_,fits,least⟩ := widen .Plain rows named same
  unfold bald_macho_chain_encoding.table.write_table at run
  simp only [lift,widened,bind_ok] at run
  obtain ⟨s,h1,run⟩ := step run
  have shown := segments_table each many few h1
  have long : s.val.length = (starts size.val format.val ((segs.val.zip pages1.val).map seen)).length := by
    simpa using congrArg List.length shown
  have short := lay_bound size.val format.val ((segs.val.zip pages1.val).map seen) (width ((segs.val.zip pages1.val).map seen).length)
    (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      simpa [seen] using few _ (List.of_mem_zip hp).2)
  have count : ((segs.val.zip pages1.val).map seen).length = segs.val.length := by simp [each]
  rw [starts_length,count] at long
  rw [count] at short
  have low : s.val.length < 2 ^ 31 := by
    have : width segs.val.length = 8*((4+4*segs.val.length+7)/8) := rfl
    omega
  have rows_ : (Slice.len rows).val = rows.val.length := by simp
  have s_ : (alloc.vec.Vec.len s).val = s.val.length := by simp
  have head : (UScalar.cast .Usize table.HEADER).val = 32 := by simp [table.HEADER]
  obtain ⟨w1,w2⟩ := width_run g
  obtain ⟨r1,r2⟩ := raw_run g
  have w3 : importSize (kind g) ≤ 16 := by rcases known g with h | h | h <;> simp [h,importSize]
  have w4 : importSize (kind g) * rows.val.length ≤ 16 * 2 ^ 24 := Nat.mul_le_mul w3 (by omega)
  obtain ⟨⟨a,a1,a2⟩,a3⟩ := sum (a := UScalar.cast .Usize table.HEADER) (b := alloc.vec.Vec.len s) (by omega)
  obtain ⟨⟨p,p1,p2⟩,p3⟩ := product (a := size_ g) (b := Slice.len rows) (by rw [w2,rows_]; omega)
  rw [head,s_] at a2 a3
  rw [w2,rows_] at p2 p3
  obtain ⟨a,b,ha,hb,run⟩ : ∃ a b : Std.Usize, a.val = 32 + s.val.length ∧
      b.val = 32 + s.val.length + importSize (kind g) * rows.val.length ∧ finish g a b s rows names = ok (some out) := by
    first
      | (obtain ⟨⟨b,b1,b2⟩,_⟩ := sum (a := a) (b := p) (by omega)
         simp only [w1,a1,p1,b1,bind_ok] at run
         split at run
         · simp at run
         obtain ⟨_,_,run⟩ := step run
         obtain ⟨_,_,run⟩ := step run
         simp only [r1,bind_ok] at run
         exact ⟨a,b,a2,by omega,by simpa [finish,table.HEADER,alloc.vec.Vec.with_capacity] using run⟩)
      | (obtain ⟨_,b3⟩ := sum (a := Std.Usize.wrapping_add (UScalar.cast .Usize table.HEADER) (alloc.vec.Vec.len s))
           (b := Std.Usize.wrapping_mul (size_ g) (Slice.len rows)) (by omega)
         simp only [w1,bind_ok] at run
         split at run
         · simp at run
         obtain ⟨_,_,run⟩ := step run
         simp only [r1,bind_ok] at run
         exact ⟨_,_,a3,b3.trans (by rw [a3,p3]),by simpa [finish,table.HEADER,alloc.vec.Vec.with_capacity] using run⟩)
  unfold finish at run
  obtain ⟨o1,h1,run⟩ := step run
  obtain ⟨o2,h2,run⟩ := step run
  obtain ⟨o3,h3,run⟩ := step run
  obtain ⟨o4,h4,run⟩ := step run
  obtain ⟨n,h5,run⟩ := step run
  obtain ⟨o5,h6,run⟩ := step run
  obtain rfl : o5 = out := by simpa using run
  have e1 := put_fields h1
  have none_ : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have cast_ {x : Std.Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  have listed : (Array.to_slice (Array.make 8#usize [0#u32,32#u32,UScalar.cast .U32 a,UScalar.cast .U32 b,
      UScalar.cast .U32 (Slice.len rows),code g,0#u32,0#u32])).val = [0#u32,32#u32,UScalar.cast .U32 a,UScalar.cast .U32 b,
      UScalar.cast .U32 (Slice.len rows),code g,0#u32,0#u32] := rfl
  rw [listed] at e1
  simp only [List.map_cons,List.map_nil,cast_ (x := a) (by omega),cast_ (x := b) (by omega),
    cast_ (x := Slice.len rows) (by omega),ha,hb,rows_,r2,none_] at e1
  have e2 := append h2
  rw [deref] at e2
  have l2 : o2.val.length = 32 + s.val.length := by
    have := congrArg List.length e1
    simp only [octets,List.length_map,List.length_append,raw_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_nil] at this
    rw [e2,List.length_append,this]; omega
  obtain ⟨m,made,e3⟩ := put_imports (out := o2) (r := o3) (named := named) (by
    rw [List.forall₂_iff_get] at same fits ⊢
    exact ⟨same.1,fun i h1 h2 => ⟨(same.2 i h1 h2).1,fits.2 i h1 h2⟩⟩) (by scalar_tac) h3
  have pairs : (places rows.val named).length = rows.val.length := by simp [places,same.length_eq]
  have lm := importBytes_length (known g) made
  rw [pairs] at lm
  have e4 := append h4
  have l4 : o4.val.length = 32 + s.val.length + m.length + names.val.length := by
    have := congrArg List.length e3
    simp only [octets,List.length_map,List.length_append] at this
    rw [e4,List.length_append,this,l2]
  refine ⟨g,m,made,fun h => least h (by cases h <;> decide),?_⟩
  rw [padded h5 h6,l4,e4]
  simp only [octets] at e3 e1 shown ⊢
  rw [List.map_append,e3,e2,List.map_append,e1,shown,laid,← shown,← lm]
  simp only [List.length_map,List.map_nil,List.nil_append,octets]
  rfl

#print axioms write_table

end MachoChainWhole
