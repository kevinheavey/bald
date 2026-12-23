import MachoPageDirectory

/-! What a table of chained fixups holds after one segment got more pages. -/
open Aeneas Aeneas.Std Result
open MachoOctets (step)
open MachoChainRecord (Buffer append)
open bald_macho_incr_chain_pages
namespace MachoPageGrow
open MachoPageChains MachoPageRecord MachoPageDirectory
set_option linter.unusedSimpArgs false

/-- The table `l` with `rec` in place of the bytes from `at_` to `stop`. The positions of the imports, the strings and the
records after it move by the same distance, and nothing else changes. -/
def image (l : List Std.U8) (starts root at_ stop : Nat) (infos : List Nat) (rec : List Std.U8) : List Std.U8 :=
  let far := rec.length - (stop-at_)
  l.take 8 ++ wire 4 (word l 8 + far) ++ wire 4 (word l 12 + far) ++ (l.take (starts+4)).drop 16 ++
    (infos.mapIdx (moved root (at_-starts) (stop-starts) far)).flatMap (wire 4) ++ (l.take at_).drop (starts+4+4*infos.length) ++ rec ++ l.drop stop

theorem replaced_exact {l rec : Slice Std.U8} {starts root at_ stop : Std.Usize} {infos : Slice Std.U32} {out : Buffer}
    (host : 2^36 ≤ Std.Usize.max) (low : starts.val < 2^32) (few : infos.val.length < 2^32) (ends : at_.val ≤ stop.val)
    (short : rec.val.length < 2^33) (run : grow.replaced l starts infos root at_ stop rec = ok (.Ok out)) :
    out.val = image l.val starts.val root.val at_.val stop.val (infos.val.map (·.val)) rec.val ∧ 16 ≤ starts.val+4 ∧
      starts.val+4+4*infos.val.length ≤ at_.val ∧ stop.val ≤ l.val.length ∧ stop.val-at_.val ≤ rec.val.length ∧
      word l.val 8 + (rec.val.length-(stop.val-at_.val)) < 2^32 ∧ word l.val 12 + (rec.val.length-(stop.val-at_.val)) < 2^32 := by
  unfold grow.replaced at run
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
  have small (x : Std.U32) : x.val < 2^32 := x.hBounds
  ask run imports h1
  go run _ a1
  obtain rfl := by simpa [lift] using a1
  ask run symbols h2
  go run _ a2
  obtain rfl := by simpa [lift] using a2
  go run table a3
  have table_ := sum (by either a3) (by omega)
  ask run head h3
  ask run fields h4
  go run rows a4
  have len : (Slice.len infos).val = infos.val.length := by simp
  have rows_ := product (by either a4) (by rw [len,four]; omega)
  go run gap a5
  have gap_ := sum (by either a5) (by rw [table_,rows_,len,four]; omega)
  ask run mid h5
  ask run rest h6
  have order : starts.val ≤ at_.val := by have := (got h5).2.1; omega
  go run cut a6
  have cut_ := less (by either a6) ends
  have reclen : (Slice.len rec).val = rec.val.length := by simp
  ask run far h7
  obtain h7 : Std.Usize.checked_sub (Slice.len rec) cut = some far := by simpa [lift] using h7
  have sub := Std.Usize.checked_sub_bv_spec (Slice.len rec) cut
  rw [h7] at sub
  have far_ : cut.val ≤ rec.val.length ∧ far.val = rec.val.length - cut.val := by
    rw [reclen] at sub; exact ⟨by omega,by omega⟩
  go run newImports a7
  have newImports_ := sum (by either a7) (by rw [wide]; have := small imports; omega)
  fit run i h8
  go run newSymbols a8
  have newSymbols_ := sum (by either a8) (by rw [wide]; have := small symbols; omega)
  fit run s h9
  go run size_ gone
  go run r1 p1
  go run _ b1
  obtain rfl := by simpa [lift] using b1
  go run _ b2
  obtain rfl := by simpa [lift] using b2
  go run r2 p2
  go run _ b3
  obtain rfl := by simpa [lift] using b3
  go run _ b4
  obtain rfl := by simpa [lift] using b4
  go run r3 p3
  go run r4 p4
  go run place c1
  have place_ := less (by either c1) order
  go run last c2
  have last_ := less (by either c2) (by omega)
  go run ⟨o,r5⟩ p5
  rcases o with ⟨⟩ | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  go run cf gone
  obtain rfl : core.ops.control_flow.ControlFlow.Continue () = cf := by simpa using gone
  go run r6 p6
  go run r7 p7
  go run r8 p8
  obtain rfl : r8 = out := by simpa using run
  obtain ⟨_,imports_⟩ := read_word h1
  obtain ⟨_,symbols_⟩ := read_word h2
  obtain ⟨head_,_⟩ := got_to h3
  obtain ⟨fields_,f1,f2⟩ := got h4
  obtain ⟨mid_,m1,m2⟩ := got h5
  obtain ⟨rest_,t1⟩ := got_from h6
  obtain ⟨_,put⟩ := put_directory_exact p5
  have e8 : (8#usize : Std.Usize).val = 8 := rfl
  have e12 : (12#usize : Std.Usize).val = 12 := rfl
  have e16 : (16#usize : Std.Usize).val = 16 := rfl
  rw [e8] at imports_ head_
  rw [e12] at symbols_
  rw [e16] at fields_ f1
  rw [wide,imports_,far_.2,cut_] at newImports_
  rw [wide,symbols_,far_.2,cut_] at newSymbols_
  have := small i
  have := small s
  rw [len,four] at rows_
  refine ⟨?_,by omega,by omega,t1,by omega,by omega,by omega⟩
  rw [append p8,append p7,append p6,put,append p4,append32 p3,append32 p2,append p1,rest_,mid_,fields_,head_,h8,h9,newImports_,newSymbols_,
    place_,last_,far_.2,cut_,gap_,rows_,table_,four,image]
  have none_ : (alloc.vec.Vec.with_capacity Std.U8 size_).val = [] := rfl
  have numbers (f : Nat → Nat → Nat) : (infos.val.map (·.val)).mapIdx f = infos.val.mapIdx fun i w => f i w.val := by
    apply List.ext_getElem?; intro i; simp [List.getElem?_mapIdx,Function.comp_def]
  rw [none_,numbers,List.length_map,Nat.mul_comm infos.val.length 4,List.nil_append]

theorem lent {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := Slice.from_val _ _

theorem vec_at {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index] at run
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i h
    obtain rfl := by simpa using run
    exact h

private theorem zeros_run {l : Slice Std.U8} {stop : Std.Usize} : ∀ (left : Nat) (p r : Std.Usize), left = stop.val - p.val →
    grow.zeros_loop l p stop = ok r → stop.val ≤ r.val → ∀ i, p.val ≤ i → i < stop.val → l.val[i]? = some 0#u8 := by
  intro left
  induction left with
  | zero => intro p r all _ _ i lo hi; omega
  | succ left ih =>
    intro p r all run far i lo hi
    unfold grow.zeros_loop at run
    rw [loop.eq_def] at run
    go run c body
    simp only [grow.zeros_loop.body,show p < stop from by change p.val < stop.val; omega,ite_true] at body
    go body o get
    go body b test
    have at_ : o = l.val[p.val]? := by
      simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using get.symm
    by_cases zero_ : o = some 0#u8
    · have : b = true := by subst zero_; have t : ok true = ok b := test; simpa using t.symm
      subst this
      simp only [ite_true] at body
      go body q next
      obtain rfl : _ = c := by simpa using body
      have := stop.hBounds
      have one : (1#usize : Std.Usize).val = 1 := rfl
      have q_ := sum (by either next) (by rw [one]; scalar_tac)
      by_cases first : i = p.val
      · rw [first,← at_,zero_]
      · exact ih q r (by omega) run far i (by omega) hi
    · have : b = false := by
        rcases o with _ | x
        · simpa using test.symm
        · by_cases z : x = 0#u8
          · exact absurd (congrArg some z) zero_
          · have t : ok false = ok b := by
              rw [← test]
              simp only
              split
              · exact absurd rfl z
              · rfl
            simpa using t.symm
      subst this
      simp only [Bool.false_eq_true,ite_false,ok.injEq] at body
      subst body
      obtain rfl : p = r := by simpa using run
      omega

theorem zeros_exact {l : Slice Std.U8} {p stop : Std.Usize} (run : grow.zeros l p stop = ok true) :
    ∀ i, p.val ≤ i → i < stop.val → l.val[i]? = some 0#u8 := by
  unfold grow.zeros at run
  go run r loop_
  refine zeros_run _ p r rfl loop_ ?_
  simpa using run

/-- Where the first record goes that starts more than `above` behind the directory, or the imports if there is none. -/
def Place (infos : List Nat) (starts imports above p : Nat) : Prop :=
  (∃ n ∈ infos, above < n ∧ (∀ x ∈ infos, above < x → n ≤ x) ∧ p = starts + n) ∨ ((∀ x ∈ infos, x ≤ above) ∧ p = imports)

private theorem place_of {l : List Std.U32} {starts imports p : Std.Usize} {above : Nat} {o : Option Std.U32} (next : Next l above o)
    (is : p.val = o.elim imports.val (starts.val + ·.val)) :
    Place (l.map (·.val)) starts.val imports.val above p.val := by
  obtain ⟨fits,least⟩ := next
  cases o with
  | none =>
    refine .inr ⟨?_,is⟩
    intro x mem
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp mem
    by_contra h
    obtain ⟨_,none_,_⟩ := least w m (by omega)
    simp at none_
  | some w =>
    refine .inl ⟨w.val,List.mem_map_of_mem (fits w rfl).2,(fits w rfl).1,?_,is⟩
    intro x mem over
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,same,le⟩ := least y m over
    obtain rfl : w = _ := by simpa using same
    exact le

/-- The record of a segment with `m` pages and no fixups. -/
def blank (size format offset m : Nat) : List Std.U8 :=
  wire 4 (22+2*m) ++ wire 2 size ++ wire 2 format ++ wire 8 offset ++ wire 4 0 ++ wire 2 m ++ List.replicate (2*m) 255#u8 ++ pad (22+2*m)

theorem blank_length (size format offset m : Nat) : (blank size format offset m).length = 22 + 2*m + (8-(22+2*m)%8)%8 := by
  simp [blank,pad]; omega

/-- `rec` is the record `old` of a segment with `n` pages, made longer for `m` pages: its size and page count are new, each
start is shifted, the new pages have none, and the lists follow. -/
def Longer (old : List Std.U8) (n m : Nat) (rec : List Std.U8) : Prop := ∃ ws : List Nat, ws.length = n ∧ 22 + 2*n ≤ old.length ∧
  (∀ i < n, shift (half old (22+2*i)) (m-n) = ws[i]?) ∧ old.length + 2*(m-n) < 2^32 ∧
  rec = (wire 4 (old.length + 2*(m-n)) ++ (old.take 20).drop 4 ++ wire 2 m ++ ws.flatMap (wire 2) ++
    List.replicate (2*(m-n)) 255#u8 ++ old.drop (22+2*n)) ++ pad (old.length + 2*(m-n))

theorem blank_exact {size format m : Std.U16} {o : Std.U64} {row : alloc.vec.Vec Std.U16} {r : Buffer}
    (rows : row.val = List.replicate m.val 65535#u16)
    (run : bald_macho_chain_encoding.table.put_segment (alloc.vec.Vec.new Std.U8) size format o row.deref = ok r) :
    r.val = blank size.val format.val o.val m.val := by
  have run : _root_.bald_macho_chain_encoding.table.put_segment (alloc.vec.Vec.new Std.U8) size format o row.deref = ok r := run
  have len : row.deref.val = List.replicate m.val 65535#u16 := (lent row).trans rows
  apply octets_same
  rw [MachoChainRecord.put_segment (by rw [len,List.length_replicate]; exact m.hBounds) run,len]
  have ones (k : Nat) : MachoChainRecord.raw ((List.replicate k 65535#u16).map fun x : Std.U16 => (2,x.val)) =
      List.replicate (2*k) (MachoOctets.octet 255#u8) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.map_cons,MachoChainRecord.raw,List.flatMap_cons]
      change MachoLink.Tables.le 2 65535 ++ MachoChainRecord.raw _ = _
      rw [ih,Nat.mul_succ,Nat.add_comm,List.replicate_add]; rfl
  have join (a b : List (Nat × Nat)) : MachoChainRecord.raw (a ++ b) = MachoChainRecord.raw a ++ MachoChainRecord.raw b := by
    simp [MachoChainRecord.raw]
  rw [join,ones]
  have w (n v : Nat) : (wire n v).map MachoOctets.octet = MachoLink.Tables.le n v := wire_octets n v
  simp only [List.length_replicate,blank,MachoOctets.octets,List.map_append,List.map_replicate,pad,MachoChainRecord.pad,Nat.zero_add,w,
    MachoChainRecord.raw,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.nil_append]
  simp
  exact .inr rfl

/-- What a table holds that `grow` changes: where its directory is, the segments' entries, and the imports. -/
structure Table where
  starts : Nat
  infos : List Nat
  imports : Nat

def table (l : List Std.U8) : Table where
  starts := word l 4
  infos := (List.range (word l (word l 4))).map fun i => word l (word l 4+4+4*i)
  imports := word l 8

/-- The segment at `root` gets room for `m` pages. If it had a record, that gets longer. Otherwise a new one goes before the
records of the segments behind it. -/
inductive Grew (l : List Std.U8) (root m size format offset : Nat) : List Std.U8 → Prop
  | enough (old : (table l).infos[root]? = some e) (used : e ≠ 0) (room : m ≤ half l ((table l).starts+e+20)) : Grew l root m size format offset l
  | first {p : Nat} (none_ : (table l).infos[root]? = some 0) (place : Place ((table l).infos.drop root) (table l).starts (table l).imports 0 p)
      (behind : (table l).starts+4+4*(table l).infos.length ≤ p) (inside : p ≤ l.length) :
      Grew l root m size format offset (image l (table l).starts root p p (table l).infos (blank size format offset m))
  | longer {stop e : Nat} {rec : List Std.U8} (old : (table l).infos[root]? = some e) (used : e ≠ 0)
      (place : Place (table l).infos (table l).starts (table l).imports e stop)
      (behind : 4*(table l).infos.length+4 ≤ e)
      (ends : (table l).starts+e+word l ((table l).starts+e) ≤ stop) (near : stop < (table l).starts+e+word l ((table l).starts+e) + 8)
      (inside : stop ≤ l.length)
      (blank_ : ∀ i, (table l).starts+e+word l ((table l).starts+e) ≤ i → i < stop → l[i]? = some 0#u8)
      (fewer : half l ((table l).starts+e+20) < m)
      (is : Longer ((l.drop ((table l).starts+e)).take (word l ((table l).starts+e))) (half l ((table l).starts+e+20)) m rec) :
      Grew l root m size format offset (image l (table l).starts root ((table l).starts+e) stop (table l).infos rec)

theorem regrown_exact {l : Slice Std.U8} {root : Std.Usize} {m : Std.U16} {offset size : Std.U64} {arm : Bool} {r : Option Buffer}
    (host : 2^36 ≤ Std.Usize.max) (run : grow.regrown l root m offset size arm = ok (.Ok r)) :
    Grew l.val root.val m.val (size.val % 65536) (if arm then 12 else 6) offset.val (r.elim l.val (·.val)) := by
  unfold grow.regrown at run
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have e8 : (8#usize : Std.Usize).val = 8 := rfl
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
  have small (x : Std.U32) : x.val < 2^32 := x.hBounds
  ask run starts h1
  go run _ a1
  obtain rfl := by simpa [lift] using a1
  ask run imports h2
  go run _ a2
  obtain rfl := by simpa [lift] using a2
  ask run count h3
  go run _ a3
  obtain rfl := by simpa [lift] using a3
  obtain ⟨_,starts_⟩ := read_word h1
  obtain ⟨_,imports_⟩ := read_word h2
  obtain ⟨_,count_⟩ := read_word h3
  rw [four] at starts_
  rw [e8] at imports_
  rw [wide] at count_
  split at run
  · simp at run
  rename_i known
  have known : root.val < count.val := by
    have : ¬ (UScalar.cast .Usize count : Std.Usize).val ≤ root.val := known
    rw [wide] at this; omega
  ask run infos h4
  have infos_ := directory_exact host (by rw [wide]; exact small _) (by rw [wide]; exact small _) h4
  rw [wide,wide,starts_,count_] at infos_
  have many : infos.val.length = count.val := by
    have := congrArg List.length infos_; simpa [count_,starts_] using this
  have at_most (x : Std.U32) (y : Nat) : (UScalar.cast .Usize x : Std.Usize).val + y = x.val + y := by rw [wide]
  have t : table l.val = ⟨starts.val,infos.val.map (·.val),imports.val⟩ := by
    rw [table,infos_,starts_,imports_]
  go run old get
  have entry : (infos.val.map (·.val))[root.val]? = some old.val := by rw [List.getElem?_map,vec_at get]; rfl
  split at run
  · rename_i none_
    subst none_
    go run o next
    have next := first_after_exact next
    go run p choose
    have p_ : p.val = o.elim (UScalar.cast .Usize imports : Std.Usize).val ((UScalar.cast .Usize starts : Std.Usize).val + ·.val) := by
      cases o with
      | none =>
        obtain rfl : _ = p := by simpa using choose
        rfl
      | some w =>
        obtain ⟨i,c1,choose⟩ := step choose
        obtain rfl := by simpa [lift] using c1
        have := small starts
        have := small w
        have := sum (by either choose) (by rw [wide,wide]; omega)
        simpa [wide] using this
    have place := place_of next p_
    go run format f1
    go run i c1
    obtain rfl := by simpa [lift] using c1
    go run empty c2
    obtain ⟨e',c2',rows,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU16
      bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE (core.convert.num.FromUsizeU16.from m) rfl)
    rw [c2] at c2'
    obtain rfl : empty = e' := by simpa using c2'
    go run i c3
    obtain rfl := by simpa [lift] using c3
    go run rec c4
    go run o c5
    rcases o with out | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain rfl : some out = r := by simpa using run
    have m_ : (core.convert.num.FromUsizeU16.from m).val = m.val := by simp
    have record := blank_exact (m := m) (by rw [rows,m_,none_val]) c4
    have low := small starts
    have := small count
    have : m.val < 65536 := m.hBounds
    have size_ : (UScalar.cast .U16 size : Std.U16).val = size.val % 65536 := by simp [UScalar.cast_val_eq]
    have format_ : format.val = if arm then 12 else 6 := by
      cases arm <;> (obtain rfl : _ = format := by simpa using f1) <;>
        simp [bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_ARM64E_USERLAND,
          bald_macho_incr_chain_pages.bald_macho_chain_encoding.DYLD_CHAINED_PTR_64_OFFSET]
    obtain ⟨is,_,behind,inside,_⟩ := replaced_exact host (by rw [wide]; exact low) (by rw [lent,many]; omega) (Nat.le_refl _)
      (by rw [lent,record,blank_length]; omega) c5
    rw [wide,lent,many] at behind
    rw [Option.elim_some,is,lent,lent,record,size_,format_,wide]
    rw [wide,wide,lent] at place
    have := Grew.first (l := l.val) (root := root.val) (m := m.val) (size := size.val % 65536) (format := if arm then 12 else 6)
      (offset := offset.val) (p := p.val) (by rw [t]; exact entry) (by rw [t]; simpa using place) (by rw [t]; simpa [many] using behind) inside
    rw [t] at this
    exact this
  · rename_i used
    have used : old.val ≠ 0 := fun h => used (UScalar.eq_of_val_eq h)
    have low := small starts
    have := small count
    have := small old
    have : m.val < 65536 := m.hBounds
    go run _ c1
    obtain rfl := by simpa [lift] using c1
    go run at_ c2
    have at__ := sum (by either c2) (by rw [wide,wide]; omega)
    rw [wide,wide] at at__
    ask run size1 h5
    obtain ⟨_,size_⟩ := read_word h5
    have := small size1
    go run _ c3
    obtain rfl := by simpa [lift] using c3
    go run q c4
    have twenty : (20#usize : Std.Usize).val = 20 := rfl
    have q_ := sum (by either c4) (by omega)
    ask run n h6
    obtain ⟨_,n_⟩ := read_half_some h6
    rw [q_,at__,twenty] at n_
    split at run
    · rename_i room
      have room : m.val ≤ n.val := room
      obtain rfl : none = r := by simpa using run
      exact .enough (by rw [t]; exact entry) used (by rw [t]; rw [← n_]; exact room)
    rename_i room
    have fewer : n.val < m.val := Nat.lt_of_not_le room
    go run ends c5
    have ends_ := sum (by either c5) (by rw [wide]; omega)
    rw [wide] at ends_
    go run o next
    have next := first_after_exact next
    go run stop choose
    have p_ : stop.val = o.elim (UScalar.cast .Usize imports : Std.Usize).val ((UScalar.cast .Usize starts : Std.Usize).val + ·.val) := by
      cases o with
      | none =>
        obtain rfl : _ = stop := by simpa using choose
        rfl
      | some w =>
        obtain ⟨i,c1,choose⟩ := step choose
        obtain rfl := by simpa [lift] using c1
        have := small w
        have := sum (by either choose) (by rw [wide,wide]; omega)
        simpa [wide] using this
    have place := place_of next p_
    split at run
    · simp at run
    rename_i h1
    have h1 : ends.val ≤ stop.val := Nat.le_of_not_lt h1
    split at run
    · simp at run
    go run i c6
    have i_ := less (by either c6) h1
    split at run
    · simp at run
    rename_i h2
    have h2 : i.val < 8 := Nat.lt_of_not_le h2
    go run b c7
    split at run
    swap
    · simp at run
    rename_i b_
    subst b_
    have zero_ := zeros_exact c7
    ask run part h7
    obtain ⟨part_,_,_⟩ := got h7
    go run o c8
    rcases o with rec | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    go run o c9
    rcases o with out | e
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain rfl : some out = r := by simpa using run
    have part_ : part.val = (l.val.drop (starts.val+old.val)).take size1.val := by
      rw [part_,ends_,at__,List.drop_take,Nat.add_sub_cancel_left]
    have longer : Longer part.val n.val m.val rec.val := grown_exact (by omega) (by rw [part_,List.length_take]; omega) fewer c8
    have short : rec.val.length < 2^33 := by
      obtain ⟨ws,count_,some_,_,most,is⟩ := longer
      rw [is]
      simp only [List.length_append,wire_length,flatMap_wire,List.length_replicate,List.length_drop,List.length_take,pad,count_]
      omega
    obtain ⟨is,_,behind,inside,_⟩ := replaced_exact host (by rw [wide]; exact low) (by rw [lent,many]; omega) (by omega)
      (by rw [lent]; exact short) c9
    rw [wide,lent,many] at behind
    rw [Option.elim_some,is,lent,lent,wide,at__]
    rw [wide,wide,lent] at place
    rw [at__] at size_
    have := Grew.longer (l := l.val) (root := root.val) (m := m.val) (size := size.val % 65536) (format := if arm then 12 else 6)
      (offset := offset.val) (stop := stop.val) (e := old.val) (rec := rec.val) (by rw [t]; exact entry) used
    rw [t] at this
    simp only [List.length_map,many,← size_,← n_] at this
    exact this (by simpa using place) (by omega) (by omega) (by omega) inside (by intro i lo hi; exact zero_ i (by omega) hi) fewer
      (part_ ▸ longer)

/-- What `grow` leaves when it succeeds. -/
theorem grow_exact {l out : Buffer} {root : Std.Usize} {m : Std.U16} {offset size : Std.U64} {arm : Bool}
    (host : 2^36 ≤ Std.Usize.max) (run : grow.grow l root m offset size arm = ok (.Ok (),out)) :
    Grew l.val root.val m.val (size.val % 65536) (if arm then 12 else 6) offset.val out.val := by
  unfold grow.grow at run
  go run o h
  rcases o with r | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    go run o e
    go e v gone
    obtain rfl : _ = o := by simpa using e
    simp at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  have grew := regrown_exact host h
  rw [lent] at grew
  cases r with
  | none => obtain rfl : l = out := by simpa using run
            exact grew
  | some b => obtain rfl : b = out := by simpa using run
              exact grew

#print axioms grow_exact
#print axioms zeros_exact
#print axioms replaced_exact

end MachoPageGrow
