import Straight
import MachoFatWords
import MachoFat

/-! The slice that Bald takes from a universal file. -/
open Aeneas Aeneas.Std Result
open LinkBytes (bytes)
open MachoFatWords (big)
open bald_macho_fat
namespace MachoFatChoice
set_option linter.unusedSimpArgs false

private theorem cast_ {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by subst n; rfl

theorem value32 (a : Std.Array Std.U8 4#usize) : (core.num.U32.from_be_bytes a).val = big a.val := by
  change (((BitVec.fromLEBytes (a.val.map Std.U8.bv).reverse).cast (by simp)).cast (by simp) : BitVec 32).toNat = _
  rw [cast_,cast_,← List.map_reverse,Stub.little]; rfl

theorem value64 (a : Std.Array Std.U8 8#usize) : (core.num.U64.from_be_bytes a).val = big a.val := by
  change (((BitVec.fromLEBytes (a.val.map Std.U8.bv).reverse).cast (by simp)).cast (by simp) : BitVec 64).toNat = _
  rw [cast_,cast_,← List.map_reverse,Stub.little]; rfl

private theorem part (d : Slice Std.U8) (p n : Std.Usize) (fits : p.val + n.val ≤ d.val.length) :
    ∃ s, bald_binary_read.slice d p n = ok (some s) ∧ s.val = Stub.field d.val p.val n.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have sum := Std.Usize.checked_add_bv_spec p n
  cases e : Std.Usize.checked_add p n with
  | none => rw [e] at sum; have : Std.Usize.max < p.val + n.val := sum; omega
  | some m =>
    rw [e] at sum
    have is : m.val = p.val + n.val := sum.2.1
    obtain ⟨s,at_,part⟩ := Stub.middle d p m (by omega) (by omega)
    have : m ≤ Slice.len d := by change m.val ≤ (Slice.len d).val; simp; omega
    refine ⟨s,?_,by rw [part,Stub.field]; congr 1; omega⟩
    simp only [bald_binary_read.slice,bald_binary_read.range_end,lift,bind_ok,e,core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,this,decide_true,ite_true,core.option.Try.branch,
      core.slice.index.Slice.index,at_]

theorem read32 (d : Slice Std.U8) (p : Std.Usize) (fits : p.val + 4 ≤ d.val.length) :
    ∃ w, bald_binary_read.read_u32_be d p = ok (some w) ∧ w.val = big (Stub.field d.val p.val 4) := by
  obtain ⟨s,cut,s_⟩ := part d p 4#usize fits
  have s_ : s.val = Stub.field d.val p.val 4 := s_
  obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) s (by rw [s_,Stub.field,List.length_take,List.length_drop]; change min 4 _ = 4; omega)
  refine ⟨core.num.U32.from_be_bytes a,?_,by rw [value32,same,s_]⟩
  simp only [bald_binary_read.read_u32_be,cut,copy,bind_ok,core.option.Try.branch,core.result.Result.ok,lift]

theorem read64 (d : Slice Std.U8) (p : Std.Usize) (fits : p.val + 8 ≤ d.val.length) :
    ∃ w, bald_binary_read.read_u64_be d p = ok (some w) ∧ w.val = big (Stub.field d.val p.val 8) := by
  obtain ⟨s,cut,s_⟩ := part d p 8#usize fits
  have s_ : s.val = Stub.field d.val p.val 8 := s_
  obtain ⟨a,copy,same⟩ := Stub.array (n := 8#usize) s (by rw [s_,Stub.field,List.length_take,List.length_drop]; change min 8 _ = 8; omega)
  refine ⟨core.num.U64.from_be_bytes a,?_,by rw [value64,same,s_]⟩
  simp only [bald_binary_read.read_u64_be,cut,copy,bind_ok,core.option.Try.branch,core.result.Result.ok,lift]

def width : IndexFormat → Nat
  | .Fat32 => 4
  | .Fat64 => 8

def row : IndexFormat → Nat
  | .Fat32 => 20
  | .Fat64 => 32

/-- A number of a slice's index entry. -/
theorem coordinate_read (d : Slice Std.U8) (f : IndexFormat) (p : Std.Usize) (fits : p.val + width f ≤ d.val.length)
    (small : big (Stub.field d.val p.val (width f)) ≤ Std.Usize.max) :
    ∃ x, coordinate d f p = ok (.Ok x) ∧ x.val = big (Stub.field d.val p.val (width f)) := by
  cases f with
  | Fat32 =>
    obtain ⟨w,run,is⟩ := read32 d p fits
    refine ⟨UScalar.cast .Usize w,?_,by simpa [width] using is⟩
    simp only [coordinate,run,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift]
  | Fat64 =>
    obtain ⟨w,run,is⟩ := read64 d p fits
    obtain ⟨r,conv,ok_,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec w)
    obtain ⟨n,rfl,n_⟩ := ok_ (by rw [is]; exact small)
    refine ⟨n,?_,n_.trans is⟩
    simp only [coordinate,run,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,conv,core.result.Result.map_err]

/-- The end of a slice whose entry says that it starts at `start` and has `size` bytes. -/
theorem span_read (d : Slice Std.U8) (f : IndexFormat) (p first : Std.Usize) (start size : Nat) (fits : p.val + 2*width f ≤ d.val.length)
    (start_ : start = big (Stub.field d.val p.val (width f))) (size_ : size = big (Stub.field d.val (p.val+width f) (width f)))
    (behind : first.val ≤ start) (some_ : size ≠ 0) (inside : start + size ≤ d.val.length) :
    ∃ x y, span d f p first = ok (.Ok (x,y)) ∧ x.val = start ∧ y.val = start + size := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨w,word,w_⟩ : ∃ w, IndexFormat.word f = ok w ∧ w.val = width f := by cases f <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨x,run1,x_⟩ := coordinate_read d f p (by omega) (by omega)
  obtain ⟨q,add,wadd,q_⟩ := Straight.plusSize p w (by omega)
  obtain ⟨z,run2,z_⟩ := coordinate_read d f q (by omega) (by rw [q_,w_]; omega)
  rw [q_,w_,← size_] at z_
  rw [← start_] at x_
  have sum := Std.Usize.checked_add_bv_spec x z
  cases e : Std.Usize.checked_add x z with
  | none => rw [e] at sum; have : Std.Usize.max < x.val + z.val := sum; omega
  | some y =>
    rw [e] at sum
    have y_ : y.val = x.val + z.val := sum.2.1
    have h1 : ¬ x < first := by change ¬ x.val < first.val; omega
    have h2 : ¬ z = 0#usize := by intro h; rw [h] at z_; exact some_ z_.symm
    have h3 : ¬ y > Slice.len d := by change ¬ (Slice.len d).val < y.val; simp; omega
    refine ⟨x,y,?_,x_,by omega⟩
    simp only [span,run1,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,word,add,wadd,lift,run2,h1,h2,h3,ite_false,e,core.option.Option.ok_or]

/-- What the index says of a slice: its CPU type and subtype, its start and its size. -/
structure Entry where
  cpu : Nat
  sub : Nat
  start : Nat
  size : Nat

def entry (l : List Std.U8) (f : IndexFormat) (i : Nat) : Entry where
  cpu := big (Stub.field l (8+row f*i) 4)
  sub := big (Stub.field l (8+row f*i+4) 4)
  start := big (Stub.field l (8+row f*i+8) (width f))
  size := big (Stub.field l (8+row f*i+8+width f) (width f))

/-- The subtype without the flags in its upper byte. -/
def Entry.plain (e : Entry) : Nat := e.sub % 2^24

def Entry.place (e : Entry) : Nat × Nat := (e.start,e.start+e.size)

/-- The first slice with the CPU type and the subtype, apart from the flags, or else the first with the CPU type. -/
def pick (cpu sub : Nat) (l : List Entry) : Option Entry :=
  (l.find? fun e => e.cpu = cpu ∧ e.plain = sub).or (l.find? fun e => e.cpu = cpu)

theorem sameCpu (v : Std.U32) (c : Std.I32) : UScalar.hcast .I32 v = c ↔ v.val = c.bv.toNat := by
  rw [IScalar.eq_equiv_bv_eq,← BitVec.toNat_inj,Straight.bvHcastU]
  have : (v.bv.setWidth 32).toNat = v.val := by simp
  exact Eq.congr_left this

theorem sameSub (v : Std.U32) (c : Std.I32) : (∃ m, CPU_SUBTYPE_MASK = ok m ∧ ((UScalar.hcast .I32 v &&& ~~~m) = c ↔ v.val % 2^24 = c.bv.toNat)) := by
  refine ⟨UScalar.hcast .I32 4278190080#u32,by simp only [CPU_SUBTYPE_MASK],?_⟩
  rw [IScalar.eq_equiv_bv_eq,← BitVec.toNat_inj]
  have : ((UScalar.hcast .I32 v &&& ~~~(UScalar.hcast .I32 4278190080#u32) : Std.I32).bv).toNat = v.val % 2^24 := by
    change ((v.bv.setWidth 32) &&& ~~~((4278190080#32).setWidth 32) : BitVec 32).toNat = _
    rw [show ~~~((4278190080#32).setWidth 32) = 16777215#32 from by decide,BitVec.toNat_and]
    simp only [BitVec.setWidth_eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  exact Eq.congr_left this

/-- An index whose slices are behind it, not empty, and inside the file. -/
def Sound (l : List Std.U8) (f : IndexFormat) (count : Nat) : Prop := 8+row f*count ≤ l.length ∧
  ∀ i < count, let e := entry l f i; 8+row f*count ≤ e.start ∧ e.size ≠ 0 ∧ e.start+e.size ≤ l.length

abbrev shown (o : Option (Std.Usize × Std.Usize)) : Option (Nat × Nat) := o.map fun p => (p.1.val,p.2.val)

theorem choose_run (d : Slice Std.U8) (f : IndexFormat) (count first : Std.Usize) (want : Wanted) (sound : Sound d.val f count.val)
    (first_ : first.val = 8+row f*count.val) : ∀ (left : Nat) (k : Std.Usize) (o : Option (Std.Usize × Std.Usize)), k.val + left = count.val →
      let l := (List.range' k.val left).map (entry d.val f)
      ∃ r, choose_loop d f count want first o k = ok (.Ok r) ∧
        shown r = ((l.find? fun e => e.cpu = want.cputype.bv.toNat ∧ e.plain = want.subtype.bv.toNat).map Entry.place).or
          ((shown o).or ((l.find? fun e => e.cpu = want.cputype.bv.toNat).map Entry.place)) := by
  obtain ⟨table,each⟩ := sound
  have top : d.val.length ≤ Std.Usize.max := d.property
  have shape : 8 + 2*width f ≤ row f := by cases f <;> decide
  obtain ⟨s,stride,s_⟩ : ∃ s, IndexFormat.stride f = ok s ∧ s.val = row f := by cases f <;> exact ⟨_,rfl,rfl⟩
  intro left
  induction left with
  | zero =>
    intro k o all l
    refine ⟨o,?_,by simp [l]⟩
    unfold choose_loop
    rw [loop.eq_def]
    simp only [choose_loop.body,show ¬ k < count from by change ¬ k.val < count.val; omega,ite_false,bind_ok]
  | succ left ih =>
    intro k o all l
    have less : k.val < count.val := by omega
    have room : row f*k.val + row f ≤ row f*count.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ less
    obtain ⟨p1,p2,p3⟩ := each k.val less
    simp only [entry] at p1 p2 p3
    obtain ⟨a,mul,wmul,a_⟩ := Straight.timesSize k s (by rw [s_,Nat.mul_comm]; omega)
    rw [s_,Nat.mul_comm] at a_
    obtain ⟨at_,add,wadd,at__⟩ := Straight.plusSize 8#usize a (by rw [a_]; change 8 + _ ≤ _; omega)
    have at__ : at_.val = 8 + row f*k.val := by rw [at__,a_]; rfl
    obtain ⟨b,add4,wadd4,b_⟩ := Straight.plusSize at_ 4#usize (by change _ + 4 ≤ _; omega)
    have b_ : b.val = at_.val + 4 := b_
    obtain ⟨c,add8,wadd8,c_⟩ := Straight.plusSize at_ 8#usize (by change _ + 8 ≤ _; omega)
    have c_ : c.val = at_.val + 8 := c_
    obtain ⟨j,next,wnext,j_⟩ := Straight.plusSize k 1#usize (by change _ + 1 ≤ _; have := count.hBounds; scalar_tac)
    have j_ : j.val = k.val + 1 := j_
    obtain ⟨cpu,run1,cpu_⟩ := read32 d at_ (by omega)
    obtain ⟨sub,run2,sub_⟩ := read32 d b (by omega)
    obtain ⟨x,y,run3,x_,y_⟩ := span_read d f c first (entry d.val f k.val).start (entry d.val f k.val).size (by omega)
      (by rw [c_,at__]; rfl) (by rw [c_,at__]; rfl) (by rw [first_]; exact p1) p2 p3
    have cpu_ : cpu.val = (entry d.val f k.val).cpu := by rw [cpu_,at__]; rfl
    have sub_ : sub.val = (entry d.val f k.val).sub := by rw [sub_,b_,at__]; rfl
    have place : (x.val,y.val) = (entry d.val f k.val).place := by rw [x_,y_]; rfl
    obtain ⟨m,mask,subs⟩ := sameSub sub want.subtype
    have cpus := sameCpu cpu want.cputype
    rw [cpu_] at cpus
    rw [sub_] at subs
    have subs : _ ↔ (entry d.val f k.val).plain = want.subtype.bv.toNat := subs
    have split : l = entry d.val f k.val :: (List.range' j.val left).map (entry d.val f) := by simp only [l,List.range'_succ,List.map_cons,j_]
    rw [split]
    have onward {o' : Option (Std.Usize × Std.Usize)} {r} (body : choose_loop.body d f count want first o k = ok (.cont (o',j)))
        (go : choose_loop d f count want first o' j = ok (.Ok r)) : choose_loop d f count want first o k = ok (.Ok r) := by
      unfold choose_loop at go ⊢
      rw [loop.eq_def]
      exact (Straight.pass body _).trans go
    have start : choose_loop.body d f count want first o k = (if (entry d.val f k.val).cpu = want.cputype.bv.toNat then
        if (entry d.val f k.val).plain = want.subtype.bv.toNat then ok (.done (.Ok (some (x,y))))
        else ok (.cont ((if o.isNone then some (x,y) else o),j)) else ok (.cont (o,j))) := by
      simp only [choose_loop.body,show k < count from less,ite_true,stride,mul,wmul,add,wadd,run1,bind_ok,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,lift,add4,wadd4,run2,cpus]
      by_cases sameC : (entry d.val f k.val).cpu = want.cputype.bv.toNat
      · simp only [sameC,ite_true,add8,wadd8,run3,bind_ok,mask,subs,next,wnext]
        by_cases sameS : (entry d.val f k.val).plain = want.subtype.bv.toNat
        · simp only [sameS,ite_true]
        · simp only [sameS,ite_false]
          cases o <;> simp [core.option.Option.is_none]
      · simp only [sameC,ite_false,next,wnext,bind_ok]
    by_cases sameC : (entry d.val f k.val).cpu = want.cputype.bv.toNat
    · rw [ite_eq_left sameC] at start
      by_cases sameS : (entry d.val f k.val).plain = want.subtype.bv.toNat
      · rw [ite_eq_left sameS] at start
        refine ⟨some (x,y),?_,by simp [shown,List.find?_cons,sameC,sameS,← place]⟩
        unfold choose_loop
        rw [loop.eq_def]
        refine (Straight.pass start _).trans ?_
        rfl
      · rw [ite_eq_right sameS] at start
        obtain ⟨r,go,r_⟩ := ih j (if o.isNone then some (x,y) else o) (by omega)
        refine ⟨r,onward start go,?_⟩
        rw [r_]; cases o <;> simp [shown,List.find?_cons,sameC,sameS,← place]
    · rw [ite_eq_right sameC] at start
      obtain ⟨r,go,r_⟩ := ih j o (by omega)
      refine ⟨r,onward start go,?_⟩
      rw [r_]; simp [shown,List.find?_cons,sameC]

/-- `choose` takes the slice that the index lists first for the CPU type and subtype, or else the first for the CPU type. -/
theorem choose_exact (d : Slice Std.U8) (f : IndexFormat) (count : Std.Usize) (want : Wanted) (sound : Sound d.val f count.val) :
    ∃ r, choose d f count want = ok (.Ok r) ∧
      shown r = (pick want.cputype.bv.toNat want.subtype.bv.toNat ((List.range count.val).map (entry d.val f))).map Entry.place := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨s,stride,s_⟩ : ∃ s, IndexFormat.stride f = ok s ∧ s.val = row f := by cases f <;> exact ⟨_,rfl,rfl⟩
  have table := sound.1
  obtain ⟨a,mul,wmul,a_⟩ := Straight.timesSize count s (by rw [s_,Nat.mul_comm]; omega)
  rw [s_,Nat.mul_comm] at a_
  obtain ⟨first,add,wadd,first_⟩ := Straight.plusSize 8#usize a (by rw [a_]; change 8 + _ ≤ _; omega)
  have first_ : first.val = 8 + row f*count.val := by rw [first_,a_]; rfl
  obtain ⟨r,run,r_⟩ := choose_run d f count first want sound first_ count.val 0#usize none (by simp)
  refine ⟨r,?_,?_⟩
  · have : ¬ Slice.len d < first := by change ¬ (Slice.len d).val < first.val; simp; omega
    simp only [choose,stride,mul,wmul,add,wadd,bind_ok,lift,this,ite_false]
    exact run
  · rw [r_,pick,List.range_eq_range',Option.map_or]; rfl

private theorem listed {α β} {f : α → CoreLink.Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by obtain rfl : [] = ys := by simpa [pure,Except.pure] using h
                    exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,h1,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨r,h2,h⟩ := CoreLink.bind_ok.mp h
    obtain rfl : y :: r = ys := by simpa [pure,Except.pure] using h
    exact .cons h1 (listed h2)

/-- What the reference says of a slice that it reads. -/
def Says (l : List Std.U8) (e : Entry) (s : Nat × Nat × ByteArray) : Prop := s.1 = e.cpu ∧ s.2.1 = e.sub ∧ s.2.2 = (bytes l).extract e.start (e.start+e.size)

/-- What the reference reads from the index is what Bald reads. -/
theorem indexed {l : List Std.U8} {f : IndexFormat} {all : Array (Nat × Nat × ByteArray)} (magic : (big (Stub.field l 0 4) = 0xcafebabf) ↔ f = .Fat64)
    (run : MachoLink.Read.slices (bytes l) = .ok all) :
    let count := big (Stub.field l 4 4)
    List.Forall₂ (fun i s => Says l (entry l f i) s ∧ 8+row f*count ≤ (entry l f i).start ∧ (entry l f i).start+(entry l f i).size ≤ l.length) (List.range count) all.toList := by
  intro count
  unfold MachoLink.Read.slices at run
  obtain ⟨m,h1,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨c,h2,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,rfl⟩ := (MachoFatWords.read l 0 4 m (by decide)).mp h1
  obtain ⟨_,rfl⟩ := (MachoFatWords.read l 4 4 c (by decide)).mp h2
  have shape : (if (big (Stub.field l 0 4) == 0xcafebabf) = true then 8 else 4) = width f ∧ (if (big (Stub.field l 0 4) == 0xcafebabf) = true then 32 else 20) = row f := by
    cases f with
    | Fat32 =>
      have : ¬ big (Stub.field l 0 4) = 0xcafebabf := fun h => by have := magic.mp h; simp at this
      simp [this,width,row]
    | Fat64 => simp [magic.mpr rfl,width,row]
  rw [shape.1,shape.2,Array.mapM_eq_mapM_toList] at run
  cases e : (Array.range (big (Stub.field l 4 4))).toList.mapM (m := CoreLink.Result) _ with
  | error _ => rw [e] at run; simp [Functor.map,Except.map] at run
  | ok ys =>
    rw [e] at run
    obtain rfl : ys.toArray = all := by simpa [Functor.map,Except.map] using run
    have rows := listed e
    simp only [Array.toList_range] at rows
    refine rows.imp ?_
    intro i s row_
    have some_ : 0 < width f := by cases f <;> decide
    have wide : 8+2*width f ≤ row f := by cases f <;> decide
    obtain ⟨start,r1,row_⟩ := CoreLink.bind_ok.mp row_
    obtain ⟨_,r2,row_⟩ := CoreLink.bind_ok.mp row_
    have r2 := CoreLink.require_ok.mp r2
    obtain ⟨cpu,r3,row_⟩ := CoreLink.bind_ok.mp row_
    obtain ⟨sub,r4,row_⟩ := CoreLink.bind_ok.mp row_
    obtain ⟨size,r5,row_⟩ := CoreLink.bind_ok.mp row_
    obtain ⟨part,r6,row_⟩ := CoreLink.bind_ok.mp row_
    obtain rfl : (cpu,sub,part) = s := by simpa [pure,Except.pure] using row_
    obtain ⟨_,rfl⟩ := (MachoFatWords.read l _ _ _ some_).mp r1
    obtain ⟨_,rfl⟩ := (MachoFatWords.read l _ _ _ (by decide)).mp r3
    obtain ⟨_,rfl⟩ := (MachoFatWords.read l _ _ _ (by decide)).mp r4
    obtain ⟨fits,rfl⟩ := (MachoFatWords.read l _ _ _ some_).mp r5
    obtain ⟨inside,rfl⟩ := CoreLink.slice_ok r6
    simp only [LinkBytes.bytes_size] at inside
    have same : 8+row f*i+8+width f = 8+row f*i+(8+width f) := by omega
    have r2 : 8+row f*big (Stub.field l 4 4) ≤ big (Stub.field l (8+row f*i+8) (width f)) := by simpa using r2
    exact ⟨⟨rfl,rfl,rfl⟩,r2,inside⟩

private theorem found_ {l : List Std.U8} {f : IndexFormat} {k : Nat} (p : Entry → Bool) (q : Nat × Nat × ByteArray → Bool)
    (same : ∀ e s, Says l e s → p e = q s) {is : List Nat} {all : List (Nat × Nat × ByteArray)}
    (rows : List.Forall₂ (fun i s => Says l (entry l f i) s ∧ k ≤ (entry l f i).start ∧ (entry l f i).start+(entry l f i).size ≤ l.length) is all) :
    ((is.map (entry l f)).find? p).map (fun e => (bytes l).extract e.place.1 e.place.2) = (all.find? q).map (·.2.2) := by
  induction rows with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons,same _ _ h.1]
    split
    · simp [h.1.2.2,Entry.place]
    · exact ih

/-- For any file whose index the reference can read, and whose slices are not empty, Bald takes the bytes that the reference
lists first for the CPU type and the subtype without its flags, or else those that it lists first for the CPU type. -/
theorem choose_reference (d : Slice Std.U8) (f : IndexFormat) (count : Std.Usize) (want : Wanted) {all : Array (Nat × Nat × ByteArray)}
    (magic : (big (Stub.field d.val 0 4) = 0xcafebabf) ↔ f = .Fat64) (count_ : count.val = big (Stub.field d.val 4 4)) (header : 8 ≤ d.val.length)
    (run : MachoLink.Read.slices (bytes d.val) = .ok all) (filled : ∀ s ∈ all.toList, s.2.2.size ≠ 0) :
    ∃ r, choose d f count want = ok (.Ok r) ∧ r.map (fun p => (bytes d.val).extract p.1.val p.2.val) =
      ((all.toList.find? fun s => s.1 = want.cputype.bv.toNat ∧ s.2.1 % 2^24 = want.subtype.bv.toNat).or
        (all.toList.find? fun s => s.1 = want.cputype.bv.toNat)).map (·.2.2) := by
  have rows := indexed magic run
  rw [← count_] at rows
  have each (i : Nat) (h : i < count.val) : ∃ s ∈ all.toList, Says d.val (entry d.val f i) s ∧ 8+row f*count.val ≤ (entry d.val f i).start ∧
      (entry d.val f i).start+(entry d.val f i).size ≤ d.val.length := by
    obtain ⟨size,at_⟩ := List.forall₂_iff_get.mp rows
    have h1 : i < (List.range count.val).length := by simpa using h
    have h2 : i < all.toList.length := by omega
    have := at_ i h1 h2
    refine ⟨all.toList[i],List.getElem_mem h2,?_⟩
    simpa using this
  have sound : Sound d.val f count.val := by
    constructor
    · rcases Nat.eq_zero_or_pos count.val with h | h
      · rw [h]; omega
      · obtain ⟨_,_,_,a,b⟩ := each 0 h; omega
    · intro i h
      obtain ⟨s,mem,told,a,b⟩ := each i h
      refine ⟨a,?_,b⟩
      intro empty
      apply filled s mem
      rw [told.2.2,empty]; simp
  obtain ⟨r,go,r_⟩ := choose_exact d f count want sound
  refine ⟨r,go,?_⟩
  have cut : r.map (fun p => (bytes d.val).extract p.1.val p.2.val) = (shown r).map fun p => (bytes d.val).extract p.1 p.2 := by
    cases r <;> rfl
  rw [cut,r_,pick]
  have found (p : Entry → Bool) (q : Nat × Nat × ByteArray → Bool) (same : ∀ e s, Says d.val e s → p e = q s) :
      (((List.range count.val).map (entry d.val f)).find? p).map (fun e => (bytes d.val).extract e.place.1 e.place.2) = (all.toList.find? q).map (·.2.2) := by
    exact found_ p q same rows
  have h1 := found (fun e => e.cpu = want.cputype.bv.toNat ∧ e.plain = want.subtype.bv.toNat)
    (fun s => s.1 = want.cputype.bv.toNat ∧ s.2.1 % 2^24 = want.subtype.bv.toNat) (by rintro e s ⟨a,b,_⟩; simp only [a,b]; rfl)
  have h2 := found (fun e => e.cpu = want.cputype.bv.toNat) (fun s => s.1 = want.cputype.bv.toNat) (by rintro e s ⟨a,_⟩; simp only [a])
  rw [Option.map_map,Option.map_or,Option.map_or]
  exact congrArg₂ _ h1 h2

/-- The subtype that a link prefers: the one it asks for, without its flags, or its CPU's plain one. -/
theorem wanted_exact (cpu : Std.I32) (sub : Option Std.I32) : ∃ r, wanted_subtype cpu sub = ok r ∧ r.bv.toNat = match sub with
    | some s => s.bv.toNat % 2^24
    | none => if cpu.val = 0x0100000c then 0 else if cpu.val = 12 then 9 else if cpu.val = 0x01000007 then 3 else 0 := by
  unfold wanted_subtype
  cases sub with
  | some s =>
    simp only [CPU_SUBTYPE_MASK,bind_ok,lift]
    refine ⟨_,rfl,?_⟩
    change (s.bv &&& ~~~((4278190080#32).setWidth 32) : BitVec 32).toNat = _
    rw [show ~~~((4278190080#32).setWidth 32) = 16777215#32 from by decide,BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  | none =>
    simp only
    split
    · exact ⟨_,rfl,by rw [ite_eq_left (by decide)]; simp [bald_macho_types.CPU_SUBTYPE_ARM64_ALL]⟩
    · exact ⟨_,rfl,by rw [ite_eq_right (by decide),ite_eq_left (by decide)]; simp [bald_macho_types.CPU_SUBTYPE_ARM_V7]⟩
    · exact ⟨_,rfl,by rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide)]; simp [bald_macho_types.CPU_SUBTYPE_X86_64_ALL]⟩
    · rename_i h1 h2 h3
      have g (n : Std.I32) (h : cpu ≠ n) : ¬ cpu.val = n.val := fun e => h (IScalar.eq_of_val_eq e)
      have g1 : ¬ cpu.val = 0x0100000c := g _ h1
      have g2 : ¬ cpu.val = 12 := g _ h2
      have g3 : ¬ cpu.val = 0x01000007 := g _ h3
      exact ⟨_,rfl,by rw [ite_eq_right g1,ite_eq_right g2,ite_eq_right g3]; rfl⟩

#print axioms choose_reference
#print axioms wanted_exact
#print axioms choose_exact

end MachoFatChoice
