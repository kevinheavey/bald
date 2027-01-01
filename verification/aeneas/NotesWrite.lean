import CacheEncode
import NotesImage

/-! The shipped writer of the notes. -/
open Aeneas Aeneas.Std Result
namespace NotesWrite
open CacheImage CacheFields CacheWrites CacheEncode NotesImage bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format bald_input_cache_writer.bald_input_cache_notes
set_option linter.unusedSimpArgs false

private theorem add_some {a b : Std.Usize} (h : a.val + b.val ≤ Std.Usize.max) :
    ∃ m, lift (Std.Usize.checked_add a b) = ok (some m) ∧ m.val = a.val + b.val := by
  have sum := Std.Usize.checked_add_bv_spec a b
  cases e : Std.Usize.checked_add a b with
  | none => rw [e] at sum; have : Std.Usize.max < a.val + b.val := sum; omega
  | some m => rw [e] at sum; exact ⟨m,rfl,sum.2.1⟩

private theorem count_some {a : Std.U32} (h : a.val + 1 ≤ Std.U32.max) :
    ∃ m, lift (Std.U32.checked_add a 1#u32) = ok (some m) ∧ m.val = a.val + 1 := by
  have sum := Std.U32.checked_add_bv_spec a 1#u32
  cases e : Std.U32.checked_add a 1#u32 with
  | none => rw [e] at sum; have : Std.U32.max < a.val + 1 := sum; omega
  | some m => rw [e] at sum; exact ⟨m,rfl,sum.2.1⟩

private theorem clear {w : Nat} (x m : BitVec w) (h : m.toNat = 2^3 - 1) : (x &&& ~~~m).toNat = x.toNat / 8 * 8 := by
  have same : x &&& ~~~m = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    have bit : m.getLsbD i = decide (i < 3) := by rw [BitVec.getLsbD,h,Nat.testBit_two_pow_sub_one]
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,bit,lt]
    by_cases low : i < 3
    · simp [low]
    · simp [low,Nat.add_sub_cancel' (Nat.le_of_not_lt low)]
  rw [same,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.isLt)

theorem align_exact (v : Std.Usize) (h : v.val + 7 ≤ Std.Usize.max) : ∃ r, align8 v = ok (some r) ∧ r.val = up v.val := by
  obtain ⟨m,add,mv⟩ := add_some (a := v) (b := 7#usize) (by simpa using h)
  have low : (m &&& ~~~ 7#usize).val = m.val / 8 * 8 := clear m.bv (7#usize : Std.Usize).bv (by change (7#usize : Std.Usize).val = _; rfl)
  refine ⟨m &&& ~~~ 7#usize,?_,by rw [low,mv]; rfl⟩
  unfold align8
  rw [known add]
  simp only [core.option.Option.map,align8.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize,
    align8.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,lift,bind_ok,bind_tc_ok]

/-- `e` has the bytes of `d` from `lo` to `hi`. -/
def Keep (d e : Bytes) (lo hi : Nat) : Prop := ∀ b m, lo ≤ b → b + m ≤ hi → part e b m = part d b m

theorem Keep.num {d e : Bytes} {lo hi : Nat} (k : Keep d e lo hi) {b m : Nat} (x : lo ≤ b) (y : b + m ≤ hi) : num e b m = num d b m := by
  rw [CacheImage.num,k b m x y,CacheImage.num]
theorem Keep.trans {d e f : Bytes} {lo hi : Nat} (x : Keep d e lo hi) (y : Keep e f lo hi) : Keep d f lo hi :=
  fun b m p q => (y b m p q).trans (x b m p q)
theorem Keep.less {d e : Bytes} {lo hi lo' hi' : Nat} (x : Keep d e lo hi) (p : lo ≤ lo') (q : hi' ≤ hi) : Keep d e lo' hi' :=
  fun b m r s => x b m (Nat.le_trans p r) (Nat.le_trans s q)

theorem put_keep (d : Bytes) (k : Nat) (x : Bytes) (lo hi : Nat) (room : k + x.length ≤ d.length) (apart : hi ≤ k ∨ k + x.length ≤ lo) :
    Keep d (put d k x) lo hi := fun b m p q => part_other _ _ _ _ _ room (by omega)

private theorem get_at (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some r) := by
  obtain ⟨o,run,spec⟩ := get_exact s a b
  rw [ite_eq_left ⟨order,room⟩] at spec
  obtain ⟨r,rfl,_⟩ := spec
  exact ⟨r,run⟩

/-- **One record**: the length of the path and the path. All else stays. -/
theorem record_written (head k : Std.Usize) (d : Slice Std.U8) (p : Std.Str) (big : 4 ≤ head.val) (small : p.val.length ≤ Std.U32.max)
    (room : k.val + head.val + p.val.length ≤ d.val.length) (top : d.val.length + 8 ≤ Std.Usize.max) :
    ∃ r e, encode_record_path head d k p = ok (some r,e) ∧ r.val = next head.val k.val p.val ∧ e.val.length = d.val.length ∧
      num e.val k.val 4 = p.val.length ∧ part e.val (k.val + head.val) p.val.length = p.val ∧
      (∀ lo hi, hi ≤ k.val ∨ next head.val k.val p.val ≤ lo → Keep d.val e.val lo hi) := by
  have len : p.len.val = p.val.length := by simp
  obtain ⟨a,ra,av⟩ := add_some (a := k) (b := head) (by omega)
  obtain ⟨g,rg⟩ := get_at d k a (by omega) (by omega)
  obtain ⟨d1,s1,e1⟩ := put32 d k (UScalar.cast .U32 p.len) (by omega)
  have l1 : d1.val.length = d.val.length := by rw [e1,put_length]
  obtain ⟨b,rb,bv⟩ := add_some (a := a) (b := p.len) (by omega)
  obtain ⟨t,back,cut,tv,set⟩ := get_mut_exact d1 a b (by omega) (by omega)
  have tl : t.val.length = p.val.length := by rw [tv,part_length _ _ _ (by omega)]; omega
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t p (by change t.val.length = p.val.length; exact tl))
  subst same
  obtain ⟨r,round,rv⟩ := align_exact b (by omega)
  have ev := set c (by omega)
  have fits : a.val + c.val.length ≤ d1.val.length := by omega
  have rv : r.val = next head.val k.val c.val := by rw [rv,bv,av,len]; rfl
  have past := next_le head.val k.val c.val
  refine ⟨r,back (some c),?_,rv,by rw [ev,put_length,l1],?_,?_,fun lo hi apart => ?_⟩
  · unfold encode_record_path
    have l : core.str.Str.len c = ok c.len := rfl
    have w : core.str.Str.as_bytes c = ok c := rfl
    follow [↓known l,↓known (thin (v := c.len) (by omega)),↓known ra,↓known rg,↓known s1,↓known rb,↓known cut,↓known (branch_some t),↓known w,↓known copy,↓known round]
  · rw [ev,num,part_other _ _ _ _ _ fits (by omega),← num,e1,num_self32 _ _ _ (by omega),cast32 (by omega),len]
  · rw [ev,← av]; exact part_self _ _ _ fits
  · rw [ev]
    refine Keep.trans (e := d1.val) ?_ (put_keep _ _ _ _ _ fits (by omega))
    rw [e1]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)

/-- The note that a record holds. -/
def noteOf (r : CacheNoteRecord) : Note := ⟨r.path.val,r.time.stamp.val,r.size.val,r.time.mtime_ns.val,r.content_hash.val⟩

/-- **One file note.** -/
theorem note_written (k : Std.Usize) (d : Slice Std.U8) (n : CacheNoteRecord) (small : n.path.val.length ≤ Std.U32.max)
    (room : next 32 k.val n.path.val ≤ d.val.length) (top : d.val.length + 8 ≤ Std.Usize.max) :
    ∃ r e, encode_note d k n = ok (some r,e) ∧ r.val = next 32 k.val n.path.val ∧ e.val.length = d.val.length ∧ NoteAt e.val k.val (noteOf n) ∧
      (∀ lo hi, hi ≤ k.val ∨ next 32 k.val n.path.val ≤ lo → Keep d.val e.val lo hi) := by
  have past := next_le 32 k.val n.path.val
  obtain ⟨r,d1,run,rv,l1,count,path,keep⟩ := record_written 32#usize k d n.path (by decide) small (by simp only [UScalar.ofNatCore_val_eq]; omega) top
  simp only [UScalar.ofNatCore_val_eq] at rv path keep
  obtain ⟨a4,r4,z4,v4⟩ := Straight.plusSize k 4#usize (by scalar_tac)
  have z4 : lift (Std.Usize.wrapping_add k 4#usize) = ok a4 := congrArg ok z4
  obtain ⟨a8,r8,z8,v8⟩ := Straight.plusSize k 8#usize (by scalar_tac)
  have z8 : lift (Std.Usize.wrapping_add k 8#usize) = ok a8 := congrArg ok z8
  obtain ⟨a16,r16,z16,v16⟩ := Straight.plusSize k 16#usize (by scalar_tac)
  have z16 : lift (Std.Usize.wrapping_add k 16#usize) = ok a16 := congrArg ok z16
  obtain ⟨a24,r24,z24,v24⟩ := Straight.plusSize k 24#usize (by scalar_tac)
  have z24 : lift (Std.Usize.wrapping_add k 24#usize) = ok a24 := congrArg ok z24
  simp only [UScalar.ofNatCore_val_eq] at v4 v8 v16 v24
  obtain ⟨d2,s2,e2⟩ := put32 d1 a4 n.time.stamp (by omega)
  have l2 : d2.val.length = d.val.length := by rw [e2,put_length,l1]
  obtain ⟨d3,s3,e3⟩ := put64 d2 a8 n.size (by omega)
  have l3 : d3.val.length = d.val.length := by rw [e3,put_length,l2]
  obtain ⟨d4,s4,e4⟩ := put64 d3 a16 n.time.mtime_ns (by omega)
  have l4 : d4.val.length = d.val.length := by rw [e4,put_length,l3]
  obtain ⟨d5,s5,e5⟩ := put64 d4 a24 n.content_hash (by omega)
  have l5 : d5.val.length = d.val.length := by rw [e5,put_length,l4]
  have stays : ∀ lo hi, hi ≤ a4.val ∨ a24.val + 8 ≤ lo → Keep d1.val d5.val lo hi := fun lo hi apart => by
    refine Keep.trans (e := d2.val) ?_ (Keep.trans (e := d3.val) ?_ (Keep.trans (e := d4.val) ?_ ?_))
    · rw [e2]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)
    · rw [e3]; exact put_keep _ _ _ _ _ (by rw [le64_length]; omega) (by rw [le64_length]; omega)
    · rw [e4]; exact put_keep _ _ _ _ _ (by rw [le64_length]; omega) (by rw [le64_length]; omega)
    · rw [e5]; exact put_keep _ _ _ _ _ (by rw [le64_length]; omega) (by rw [le64_length]; omega)
  refine ⟨r,d5,?_,rv,l5,⟨⟨?_,?_,by rw [l5]; exact room⟩,?_,?_,?_,?_⟩,fun lo hi apart => (keep lo hi apart).trans (stays lo hi (by omega))⟩
  · unfold encode_note
    follow [↓known run,↓known r4,↓known z4,↓known s2,↓known r8,↓known z8,↓known s3,↓known r16,↓known z16,↓known s4,↓known r24,↓known z24,↓known s5]
  · rw [(stays k.val (k.val + 4) (by omega)).num (Nat.le_refl _) (Nat.le_refl _)]; exact count
  · change part d5.val (k.val + 32) n.path.val.length = n.path.val
    rw [stays (k.val + 32) (k.val + 32 + n.path.val.length) (by omega) _ _ (Nat.le_refl _) (Nat.le_refl _)]; exact path
  · rw [← v4,e5,num_other64 _ _ _ _ _ (by omega) (by omega),e4,num_other64 _ _ _ _ _ (by omega) (by omega),e3,num_other64 _ _ _ _ _ (by omega) (by omega),e2,num_self32 _ _ _ (by omega)]; rfl
  · rw [← v8,e5,num_other64 _ _ _ _ _ (by omega) (by omega),e4,num_other64 _ _ _ _ _ (by omega) (by omega),e3,num_self64 _ _ _ (by omega)]; rfl
  · rw [← v16,e5,num_other64 _ _ _ _ _ (by omega) (by omega),e4,num_self64 _ _ _ (by omega)]; rfl
  · rw [← v24,e5,num_self64 _ _ _ (by omega)]; rfl

/-! ### All records -/

/-- The iterator gives items that stand for `xs`, one after the other, and then none. -/
def Yields {I T X : Type} (inst : core.iter.traits.iterator.Iterator I T) (see : T → X → Prop) : I → List X → Prop
  | i, [] => ∃ j, inst.next i = ok (none,j)
  | i, x :: xs => ∃ t j, inst.next i = ok (some t,j) ∧ see t x ∧ Yields inst see j xs

/-- The text of an item. -/
def Shows {T : Type} (inst : core.convert.AsRef T Std.Str) (t : T) (p : Bytes) : Prop := ∃ s : Std.Str, inst.as_ref t = ok s ∧ s.val = p

/-- Where records end. -/
def pathsEnd (a : Nat) : List Bytes → Nat
  | [] => a
  | p :: ps => pathsEnd (next 8 a p) ps
def filesEnd (a : Nat) : List Note → Nat
  | [] => a
  | n :: ns => filesEnd (next 32 a n.path) ns

theorem pathsEnd_le : ∀ (ps : List Bytes) (a : Nat), a ≤ pathsEnd a ps
  | [], _ => Nat.le_refl _
  | p :: ps, a => by have := pathsEnd_le ps (next 8 a p); have := next_le 8 a p; simp only [pathsEnd]; omega
theorem filesEnd_le : ∀ (ns : List Note) (a : Nat), a ≤ filesEnd a ns
  | [], _ => Nat.le_refl _
  | n :: ns, a => by have := filesEnd_le ns (next 32 a n.path); have := next_le 32 a n.path; simp only [filesEnd]; omega

theorem path_keep {head : Nat} {d e : Bytes} {a : Nat} {p : Bytes} (len : e.length = d.length) (h : PathAt head d a p) (big : 4 ≤ head)
    (k : Keep d e a (next head a p)) : PathAt head e a p := by
  have past := next_le head a p
  exact ⟨(k.num (Nat.le_refl _) (by omega)).trans h.count,(k _ _ (by omega) (by omega)).trans h.path,by rw [len]; exact h.room⟩
theorem note_keep {d e : Bytes} {a : Nat} {n : Note} (len : e.length = d.length) (h : NoteAt d a n) (k : Keep d e a (next 32 a n.path)) : NoteAt e a n := by
  have past := next_le 32 a n.path
  exact ⟨path_keep len h.path (by decide) k,(k.num (by omega) (by omega)).trans h.stamp,(k.num (by omega) (by omega)).trans h.size,
    (k.num (by omega) (by omega)).trans h.mtime,(k.num (by omega) (by omega)).trans h.hash⟩
theorem paths_keep {d e : Bytes} (len : e.length = d.length) : ∀ {ps : List Bytes} {a : Nat}, NotesImage.Paths d a ps (pathsEnd a ps) →
    Keep d e a (pathsEnd a ps) → NotesImage.Paths e a ps (pathsEnd a ps)
  | [], _, h, _ => h
  | p :: ps, a, h, k => by
    have := next_le 8 a p; have := pathsEnd_le ps (next 8 a p)
    exact ⟨path_keep len h.1 (by decide) (k.less (Nat.le_refl _) (by simpa only [pathsEnd] using this)),
      paths_keep len h.2 (k.less (by omega) (Nat.le_refl _))⟩
theorem files_keep {d e : Bytes} (len : e.length = d.length) : ∀ {ns : List Note} {a : Nat}, NotesImage.Files d a ns (filesEnd a ns) →
    Keep d e a (filesEnd a ns) → NotesImage.Files e a ns (filesEnd a ns)
  | [], _, h, _ => h
  | n :: ns, a, h, k => by
    have := next_le 32 a n.path; have := filesEnd_le ns (next 32 a n.path)
    exact ⟨note_keep len h.1 (k.less (Nat.le_refl _) (by simpa only [filesEnd] using this)),
      files_keep len h.2 (k.less (by omega) (Nat.le_refl _))⟩

private theorem then_run (b : Bool) : core.bool.Bool.then_some b () = ok (if b then some () else none) := rfl

variable {N M D MP DP : Type} {iN : core.iter.traits.iterator.Iterator N CacheNoteRecord} {iM : core.iter.traits.iterator.Iterator M MP}
  {iD : core.iter.traits.iterator.Iterator D DP} {sM : core.convert.AsRef MP Std.Str} {sD : core.convert.AsRef DP Std.Str}

/-- The direct inputs. -/
theorem inputs_written : ∀ (ps : List Bytes) (i : D) (d : Slice Std.U8) (k : Std.Usize) (c : Std.U32), Yields iD (Shows sD) i ps →
    pathsEnd k.val ps ≤ d.val.length → d.val.length + 8 ≤ Std.Usize.max → (∀ p ∈ ps, p.length ≤ Std.U32.max) → c.val + ps.length ≤ Std.U32.max →
      ∃ e r n, encode_cache_notes_loop0_loop0_loop0 iD sD i d k c = ok (e,r,n,none) ∧ e.val.length = d.val.length ∧ r.val = pathsEnd k.val ps ∧
        n.val = c.val + ps.length ∧ NotesImage.Paths e.val k.val ps (pathsEnd k.val ps) ∧ Keep d.val e.val 0 k.val := by
  intro ps
  induction ps with
  | nil =>
    intro i d k c gives _ _ _ _
    obtain ⟨j,none_⟩ := gives
    refine ⟨d,k,c,?_,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
    have stop : encode_cache_notes_loop0_loop0_loop0.body iD sD i d k c = ok (.done (d,k,c,none)) := by
      unfold encode_cache_notes_loop0_loop0_loop0.body
      follow [↓known none_]
    rw [encode_cache_notes_loop0_loop0_loop0,loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]
  | cons p ps ih =>
    intro i d k c gives last top small count
    obtain ⟨t,j,some_,⟨s,see,rfl⟩,gives⟩ := gives
    have last : pathsEnd (next 8 k.val s.val) ps ≤ d.val.length := last
    have := pathsEnd_le ps (next 8 k.val s.val)
    have past := next_le 8 k.val s.val
    simp only [List.length_cons] at count
    obtain ⟨r,d1,run,rv,l1,cnt,path,keep⟩ := record_written 8#usize k d s (by decide) (small _ List.mem_cons_self) (by simp only [UScalar.ofNatCore_val_eq]; omega) top
    simp only [UScalar.ofNatCore_val_eq] at rv path keep
    obtain ⟨c',add,cv⟩ := count_some (a := c) (by omega)
    have step : encode_cache_notes_loop0_loop0_loop0.body iD sD i d k c = ok (.cont (j,d1,r,c')) := by
      unfold encode_cache_notes_loop0_loop0_loop0.body
      follow [↓known some_,↓known see,↓known run,↓known add]
    obtain ⟨e,r',n,rest,l2,rv',nv,rows,k1⟩ := ih j d1 r c' gives (by rw [rv,l1]; exact last) (by omega) (fun q m => small q (List.mem_cons_of_mem _ m)) (by omega)
    rw [rv] at rows k1 rv'
    refine ⟨e,r',n,?_,l2.trans l1,rv',by rw [nv,cv]; simp only [List.length_cons]; omega,
      ⟨path_keep (d := d1.val) l2 ⟨cnt,path,by omega⟩ (by decide) (k1.less (by omega) (Nat.le_refl _)),rows⟩,(keep 0 k.val (by omega)).trans (k1.less (Nat.le_refl _) (by omega))⟩
    rw [encode_cache_notes_loop0_loop0_loop0,loop.eq_def]; simp only [step,bind_ok,bind_tc_ok]; exact rest

/-- A path that stands for a variable of the environment. -/
def probe (p : Bytes) : Bool := (core.str.pattern.width (core.str.pattern.PatternStr.literals environment.PREFIX) p).isSome

private theorem is_probe_exact (s : Std.Str) : environment.is_probe s = ok (probe s.val) := rfl

private theorem flag_val (b : Bool) : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by cases b <;> rfl

/-- The missed paths, the direct inputs, and what counts them. -/
theorem misses_written {ds : List Bytes} {inputs : D} (gives' : Yields iD (Shows sD) inputs ds) (small' : ∀ p ∈ ds, p.length ≤ Std.U32.max) (count' : ds.length ≤ Std.U32.max) :
    ∀ (ps : List Bytes) (i : M) (d : Slice Std.U8) (k : Std.Usize) (c : Std.U32) (b : Bool), Yields iM (Shows sM) i ps →
    16 ≤ k.val → pathsEnd (pathsEnd k.val ps) ds ≤ d.val.length → d.val.length + 8 ≤ Std.Usize.max → (∀ p ∈ ps, p.length ≤ Std.U32.max) → c.val + ps.length ≤ Std.U32.max →
      ∃ e r, encode_cache_notes_loop0_loop0 iM iD sM sD i inputs d k c b = ok (e,r,none,0#u32) ∧ e.val.length = d.val.length ∧ r.val = pathsEnd (pathsEnd k.val ps) ds ∧
        NotesImage.Paths e.val k.val ps (pathsEnd k.val ps) ∧ NotesImage.Paths e.val (pathsEnd k.val ps) ds (pathsEnd (pathsEnd k.val ps) ds) ∧
        num e.val 4 4 = c.val + ps.length ∧ num e.val 8 4 = ds.length ∧ num e.val 12 4 = (if b || ps.any probe then 1 else 0) ∧
        Keep d.val e.val 0 4 ∧ Keep d.val e.val 16 k.val := by
  intro ps
  induction ps with
  | nil =>
    intro i d k c b gives low last top _ _
    obtain ⟨j,none_⟩ := gives
    have last : pathsEnd k.val ds ≤ d.val.length := last
    have := pathsEnd_le ds k.val
    obtain ⟨d1,s1,e1⟩ := put32 d 4#usize c (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l1 : d1.val.length = d.val.length := by rw [e1,put_length]
    obtain ⟨d2,s2,e2⟩ := put32 d1 12#usize (core.convert.num.FromU32Bool.from b) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l2 : d2.val.length = d.val.length := by rw [e2,put_length,l1]
    obtain ⟨d3,r,n,run,l3,rv,nv,rows,k3⟩ := inputs_written ds inputs d2 k 0#u32 gives' (by rw [l2]; exact last) (by omega) small' (by simp; exact count')
    obtain ⟨d4,s4,e4⟩ := put32 d3 8#usize n (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l4 : d4.val.length = d.val.length := by rw [e4,put_length,l3,l2]
    simp only [UScalar.ofNatCore_val_eq] at e1 e2 e4 nv
    have k4 : ∀ lo hi, hi ≤ 8 ∨ 12 ≤ lo → Keep d3.val d4.val lo hi := fun lo hi apart => by
      rw [e4]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)
    have k2 : ∀ lo hi, hi ≤ 12 ∨ 16 ≤ lo → Keep d1.val d2.val lo hi := fun lo hi apart => by
      rw [e2]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)
    have k1 : ∀ lo hi, hi ≤ 4 ∨ 8 ≤ lo → Keep d.val d1.val lo hi := fun lo hi apart => by
      rw [e1]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)
    refine ⟨d4,r,?_,l4,rv,rfl,paths_keep (by rw [l4,l3,l2]) rows (k4 k.val (pathsEnd k.val ds) (by omega)),?_,?_,?_,?_,?_⟩
    · have stop : encode_cache_notes_loop0_loop0.body iM iD sM sD inputs i d k c b = ok (.done (d4,r,none,0#u32)) := by
        unfold encode_cache_notes_loop0_loop0.body
        follow [↓known none_,↓known s1,↓known s2,↓known run,↓known s4]
      rw [encode_cache_notes_loop0_loop0,loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]
    · rw [(k4 0 8 (by omega)).num (by omega) (by omega),(k3.less (Nat.zero_le 0) low).num (by omega) (by omega),(k2 0 12 (by omega)).num (by omega) (by omega),e1,num_self32 _ _ _ (by omega)]; rfl
    · rw [e4,num_self32 _ _ _ (by omega),nv,Nat.zero_add]
    · rw [(k4 12 16 (by omega)).num (by omega) (by omega),(k3.less (Nat.zero_le 0) low).num (by omega) (by omega),e2,num_self32 _ _ _ (by omega),flag_val]; simp
    · exact (k1 0 4 (by omega)).trans ((k2 0 4 (by omega)).trans ((k3.less (Nat.le_refl _) (by omega)).trans (k4 0 4 (by omega))))
    · exact (k1 16 _ (by omega)).trans ((k2 16 _ (by omega)).trans ((k3.less (by omega) (Nat.le_refl _)).trans (k4 16 _ (by omega))))
  | cons p ps ih =>
    intro i d k c b gives low last top small count
    obtain ⟨t,j,some_,⟨s,see,rfl⟩,gives⟩ := gives
    have last : pathsEnd (pathsEnd (next 8 k.val s.val) ps) ds ≤ d.val.length := last
    have := pathsEnd_le ps (next 8 k.val s.val)
    have := pathsEnd_le ds (pathsEnd (next 8 k.val s.val) ps)
    have past := next_le 8 k.val s.val
    simp only [List.length_cons] at count
    obtain ⟨r,d1,run,rv,l1,cnt,path,keep⟩ := record_written 8#usize k d s (by decide) (small _ List.mem_cons_self) (by simp only [UScalar.ofNatCore_val_eq]; omega) top
    simp only [UScalar.ofNatCore_val_eq] at rv path keep
    obtain ⟨c',add,cv⟩ := count_some (a := c) (by omega)
    have step : encode_cache_notes_loop0_loop0.body iM iD sM sD inputs i d k c b = ok (.cont (j,d1,r,c',b || probe s.val)) := by
      unfold encode_cache_notes_loop0_loop0.body
      follow [↓known some_,↓known see,↓known (is_probe_exact s),↓known run,↓known add]
    obtain ⟨e,r',rest,l2,rv',rows,rows',n4,n8,n12,k1,k2⟩ := ih j d1 r c' (b || probe s.val) gives (by omega) (by rw [rv,l1]; exact last) (by omega) (fun q m => small q (List.mem_cons_of_mem _ m)) (by omega)
    rw [rv] at rows rows' k2 rv'
    refine ⟨e,r',?_,l2.trans l1,rv',⟨path_keep (d := d1.val) l2 ⟨cnt,path,by omega⟩ (by decide) (k2.less (by omega) (Nat.le_refl _)),rows⟩,rows',
      by rw [n4,cv]; simp only [List.length_cons]; omega,n8,by rw [n12,List.any_cons,Bool.or_assoc],(keep 0 4 (by omega)).trans k1,(keep 16 k.val (by omega)).trans (k2.less (Nat.le_refl _) (by omega))⟩
    rw [encode_cache_notes_loop0_loop0,loop.eq_def]; simp only [step,bind_ok,bind_tc_ok]; exact rest

/-- The file notes, and all after them. -/
theorem files_written {ms ds : List Bytes} {misses : M} {inputs : D} (gm : Yields iM (Shows sM) misses ms) (gd : Yields iD (Shows sD) inputs ds)
    (sm : ∀ p ∈ ms, p.length ≤ Std.U32.max) (sd : ∀ p ∈ ds, p.length ≤ Std.U32.max) (cm : ms.length ≤ Std.U32.max) (cd : ds.length ≤ Std.U32.max) :
    ∀ (ns : List Note) (i : N) (d : Slice Std.U8) (k : Std.Usize) (c : Std.U32), Yields iN (fun r n => noteOf r = n) i ns →
    16 ≤ k.val → pathsEnd (pathsEnd (filesEnd k.val ns) ms) ds = d.val.length → d.val.length + 8 ≤ Std.Usize.max →
    (∀ n ∈ ns, n.path.length ≤ Std.U32.max) → c.val + ns.length ≤ Std.U32.max →
      ∃ e, encode_cache_notes_loop0 iN iM iD sM sD i misses inputs d k c = ok (.Ok (),e,0#u32) ∧ e.val.length = d.val.length ∧
        NotesImage.Files e.val k.val ns (filesEnd k.val ns) ∧ NotesImage.Paths e.val (filesEnd k.val ns) ms (pathsEnd (filesEnd k.val ns) ms) ∧
        NotesImage.Paths e.val (pathsEnd (filesEnd k.val ns) ms) ds d.val.length ∧
        num e.val 0 4 = c.val + ns.length ∧ num e.val 4 4 = ms.length ∧ num e.val 8 4 = ds.length ∧ num e.val 12 4 = (if ms.any probe then 1 else 0) ∧
        Keep d.val e.val 16 k.val := by
  intro ns
  induction ns with
  | nil =>
    intro i d k c gives low last top _ _
    obtain ⟨j,none_⟩ := gives
    have last : pathsEnd (pathsEnd k.val ms) ds = d.val.length := last
    have := pathsEnd_le ds (pathsEnd k.val ms)
    have := pathsEnd_le ms k.val
    obtain ⟨d1,s1,e1⟩ := put32 d 0#usize c (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l1 : d1.val.length = d.val.length := by rw [e1,put_length]
    obtain ⟨e,r,run,l2,rv,rows,rows',n4,n8,n12,k1,k2⟩ := misses_written (iM := iM) (iD := iD) (sM := sM) (sD := sD) gd sd cd ms misses d1 k 0#u32 false gm low (by omega) (by omega) sm (by simp; exact cm)
    simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at e1 n4
    rw [last] at rows' rv
    refine ⟨e,?_,by omega,rfl,rows,rows',?_,n4,n8,by simpa using n12,?_⟩
    · have same : r = e.len := UScalar.eq_of_val_eq (by simp; omega)
      have stop : encode_cache_notes_loop0.body iN iM iD sM sD misses inputs i d k c = ok (.done (.Ok (),e,0#u32)) := by
        unfold encode_cache_notes_loop0.body
        follow [↓known none_,↓known s1,↓known run,↓known (then_run _),same,decide_true,↓reduceIte,core.option.Option.ok_or]
      rw [encode_cache_notes_loop0,loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]
    · rw [k1.num (by omega) (by omega),e1,num_self32 _ _ _ (by omega)]; rfl
    · refine Keep.trans (e := d1.val) ?_ k2
      rw [e1]; exact put_keep _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; omega)
  | cons n ns ih =>
    intro i d k c gives low last top small count
    obtain ⟨t,j,some_,rfl,gives⟩ := gives
    have last : pathsEnd (pathsEnd (filesEnd (next 32 k.val t.path.val) ns) ms) ds = d.val.length := last
    have := filesEnd_le ns (next 32 k.val t.path.val)
    have := pathsEnd_le ms (filesEnd (next 32 k.val t.path.val) ns)
    have := pathsEnd_le ds (pathsEnd (filesEnd (next 32 k.val t.path.val) ns) ms)
    have past := next_le 32 k.val t.path.val
    simp only [List.length_cons] at count
    obtain ⟨r,d1,run,rv,l1,holds,keep⟩ := note_written k d t (small _ List.mem_cons_self) (by omega) top
    obtain ⟨c',add,cv⟩ := count_some (a := c) (by omega)
    have step : encode_cache_notes_loop0.body iN iM iD sM sD misses inputs i d k c = ok (.cont (j,d1,r,c')) := by
      unfold encode_cache_notes_loop0.body
      follow [↓known some_,↓known run,↓known add]
    obtain ⟨e,rest,l2,rows,rows',rows2,n0,n4,n8,n12,k1⟩ := ih j d1 r c' gives (by omega) (by rw [rv,l1]; exact last) (by omega) (fun q m => small q (List.mem_cons_of_mem _ m)) (by omega)
    rw [rv] at rows rows' rows2 k1
    refine ⟨e,?_,l2.trans l1,⟨note_keep (d := d1.val) l2 holds (k1.less (by omega) (Nat.le_refl _)),rows⟩,rows',by rw [← l1]; exact rows2,
      by rw [n0,cv]; simp only [List.length_cons]; omega,n4,n8,n12,(keep 16 k.val (by omega)).trans (k1.less (Nat.le_refl _) (by omega))⟩
    rw [encode_cache_notes_loop0,loop.eq_def]; simp only [step,bind_ok,bind_tc_ok]; exact rest

/-- The length of the notes. -/
def total (n : Notes) : Nat := pathsEnd (pathsEnd (filesEnd 16 n.files) n.misses) n.inputs

/-- What fits the format: no path and no list has more than 32 bits of length. -/
structure Small (n : Notes) : Prop where
  files : n.files.length ≤ Std.U32.max ∧ ∀ m ∈ n.files, m.path.length ≤ Std.U32.max
  misses : n.misses.length ≤ Std.U32.max ∧ ∀ p ∈ n.misses, p.length ≤ Std.U32.max
  inputs : n.inputs.length ≤ Std.U32.max ∧ ∀ p ∈ n.inputs, p.length ≤ Std.U32.max

/-- **The writer stores the notes that it is given.** The word at 12 says whether a missed path is a variable. -/
theorem notes_written {n : Notes} {notes : N} {misses : M} {inputs : D} {d : Slice Std.U8} (gives : Yields iN (fun r n => noteOf r = n) notes n.files)
    (gm : Yields iM (Shows sM) misses n.misses) (gd : Yields iD (Shows sD) inputs n.inputs) (small : Small n) (len : d.val.length = total n)
    (top : d.val.length + 8 ≤ Std.Usize.max) :
    ∃ e, encode_cache_notes iN iM iD sM sD notes misses inputs d = ok (.Ok (),e) ∧ NotesHold e.val n ∧ num e.val 12 4 = if n.misses.any probe then 1 else 0 := by
  have := filesEnd_le n.files 16
  have := pathsEnd_le n.misses (filesEnd 16 n.files)
  have := pathsEnd_le n.inputs (pathsEnd (filesEnd 16 n.files) n.misses)
  have long : 16 ≤ d.val.length := by unfold total at len; omega
  obtain ⟨e,run,l1,rows,rows',rows2,n0,n4,n8,n12,_⟩ := files_written (iN := iN) (iM := iM) (iD := iD) (sM := sM) (sD := sD) gm gd small.misses.2 small.inputs.2 small.misses.1 small.inputs.1
    n.files notes d 16#usize 0#u32 gives (Nat.le_refl _) len.symm top small.files.2 (by simp; exact small.files.1)
  have cut : ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨16#usize⟩ = ok (some r) := by
    have h : 16#usize ≤ d.length := long
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,h,long]
  obtain ⟨g,cut⟩ := cut
  refine ⟨e,?_,⟨by omega,by simpa using n0,n4,n8,_,_,rows,rows',by rw [l1]; exact rows2⟩,n12⟩
  unfold encode_cache_notes
  simp only [global_simps]
  follow [↓known cut,↓known run]
  split <;> rfl

/-! ### The length -/

def ends (head a : Nat) : List Bytes → Nat
  | [] => a
  | p :: ps => ends head (next head a p) ps

theorem ends_le (head : Nat) : ∀ (ps : List Bytes) (a : Nat), a ≤ ends head a ps
  | [], _ => Nat.le_refl _
  | p :: ps, a => by have := ends_le head ps (next head a p); have := next_le head a p; simp only [ends]; omega
theorem paths_ends : ∀ (ps : List Bytes) (a : Nat), pathsEnd a ps = ends 8 a ps
  | [], _ => rfl
  | p :: ps, a => paths_ends ps (next 8 a p)
theorem files_ends : ∀ (ns : List Note) (a : Nat), filesEnd a ns = ends 32 a (ns.map (·.path))
  | [], _ => rfl
  | n :: ns, a => files_ends ns (next 32 a n.path)

private theorem length_loop {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {see : core.convert.AsRef T Std.Str} (head : Std.Usize) :
    ∀ (ps : List Bytes) (i : I) (k : Std.Usize), Yields it (Shows see) i ps → ends head.val k.val ps + 8 ≤ Std.Usize.max →
      ∃ r, cache_notes_encoded_len.records_len_loop head see it i k = ok (some r) ∧ r.val = ends head.val k.val ps := by
  intro ps
  induction ps with
  | nil =>
    intro i k gives _
    obtain ⟨j,none_⟩ := gives
    refine ⟨k,?_,rfl⟩
    have stop : cache_notes_encoded_len.records_len_loop.body head see it i k = ok (.done (some k)) := by
      unfold cache_notes_encoded_len.records_len_loop.body
      follow [↓known none_]
    rw [cache_notes_encoded_len.records_len_loop,loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]
  | cons p ps ih =>
    intro i k gives top
    obtain ⟨t,j,some_,⟨s,see_,rfl⟩,gives⟩ := gives
    have := ends_le head.val ps (next head.val k.val s.val)
    have past := next_le head.val k.val s.val
    have top : ends head.val (next head.val k.val s.val) ps + 8 ≤ Std.Usize.max := top
    have len : s.len.val = s.val.length := by simp
    obtain ⟨a,ra,av⟩ := add_some (a := k) (b := head) (by omega)
    obtain ⟨b,rb,bv⟩ := add_some (a := a) (b := s.len) (by omega)
    obtain ⟨c,rc,cv⟩ := align_exact b (by omega)
    have cv : c.val = next head.val k.val s.val := by rw [cv,bv,av,len]; rfl
    have l : core.str.Str.len s = ok s.len := rfl
    have step : cache_notes_encoded_len.records_len_loop.body head see it i k = ok (.cont (j,c)) := by
      unfold cache_notes_encoded_len.records_len_loop.body
      follow [↓known some_,↓known ra,↓known see_,↓known l,↓known rb,↓known rc]
    obtain ⟨r,rest,rv⟩ := ih j c gives (by rw [cv]; exact top)
    refine ⟨r,?_,by rw [rv,cv]; rfl⟩
    rw [cache_notes_encoded_len.records_len_loop,loop.eq_def]; simp only [step,bind_ok,bind_tc_ok]; exact rest

/-- **The room that the store makes is the length of the notes.** -/
theorem length_exact {NP : Type} {jN : core.iter.traits.iterator.Iterator N NP} {sN : core.convert.AsRef NP Std.Str} {n : Notes} {notes : N} {misses : M} {inputs : D}
    (gives : Yields jN (Shows sN) notes (n.files.map (·.path))) (gm : Yields iM (Shows sM) misses n.misses) (gd : Yields iD (Shows sD) inputs n.inputs)
    (top : total n + 8 ≤ Std.Usize.max) :
    ∃ r, cache_notes_encoded_len jN iM iD sN sM sD notes misses inputs = ok (some r) ∧ r.val = total n := by
  simp only [total,files_ends,paths_ends] at top ⊢
  have a := ends_le 8 n.misses (ends 32 16 (n.files.map (·.path)))
  have b := ends_le 8 n.inputs (ends 8 (ends 32 16 (n.files.map (·.path))) n.misses)
  obtain ⟨x,rx,xv⟩ := length_loop 32#usize _ notes 16#usize gives (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at xv
  obtain ⟨y,ry,yv⟩ := length_loop 8#usize _ misses x gm (by simp only [UScalar.ofNatCore_val_eq]; rw [xv]; omega)
  simp only [UScalar.ofNatCore_val_eq] at yv
  obtain ⟨z,rz,zv⟩ := length_loop 8#usize _ inputs y gd (by simp only [UScalar.ofNatCore_val_eq]; rw [yv,xv]; omega)
  simp only [UScalar.ofNatCore_val_eq] at zv
  refine ⟨z,?_,by rw [zv,yv,xv]⟩
  unfold cache_notes_encoded_len
  simp only [global_simps,cache_notes_encoded_len.records_len]
  follow [↓known rx,↓known ry,rz]

#print axioms notes_written
#print axioms length_exact
end NotesWrite
