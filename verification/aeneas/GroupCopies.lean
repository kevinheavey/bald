import GroupRead

/-! The words of groups that lie at odd addresses. `places` gives each such
group its own part of one buffer, one after the other, and `copies` fills it. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open bald_elf_abi (Shdr)
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem number_ok {s : SectionId} {i} (h : SectionId.index s = ok i) : i.val = s.val := by
  unfold SectionId.index at h
  rw [← same h]
  exact widened s

/-- How many words the section with this number has. -/
def wordsIn (hs : List Shdr) (id : SectionId) : Nat := ((hs[id.val]?).map fun x => x.sh_size.val/4).getD 0

/-- The copies fill the buffer between these positions without gaps. -/
def Spaced (size : SectionId → Nat) : List Place → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | p :: ps, lo, hi => match p.copy with
    | none => Spaced size ps lo hi
    | some start => start.val = lo ∧ Spaced size ps (lo + size p.section) hi

theorem Spaced.le {size} : ∀ {ps lo hi}, Spaced size ps lo hi → lo ≤ hi
  | [], _, _, h => Nat.le_of_eq h
  | p :: ps, lo, hi, h => by
    unfold Spaced at h
    split at h
    · exact h.le
    · have := h.2.le; omega

theorem Spaced.add {size} {p : Place} : ∀ {ps lo mid hi}, Spaced size ps lo mid → Spaced size [p] mid hi → Spaced size (ps ++ [p]) lo hi
  | [], _, _, _, h, k => by cases h; exact k
  | q :: ps, lo, mid, hi, h, k => by
    rw [List.cons_append]
    unfold Spaced at h ⊢
    split at h
    · exact h.add k
    · exact ⟨h.1,h.2.add k⟩

/-- The words of a section lie in the file. -/
def Stored (d : List Std.U8) (x : Shdr) : Prop := x.sh_offset.val + x.sh_size.val/4*4 ≤ d.length

theorem bytes_ok {d s : Slice Std.U8} {off : Std.U64} {n : Std.Usize} (h : group_bytes d off n = ok (some s)) :
    off.val + n.val*4 ≤ d.val.length ∧ s.val = field d.val off.val (n.val*4) := by
  unfold group_bytes at h
  peel h with r fits
  peel h with o keep
  pick h with a e
  subst e
  peel h with o stop
  pick h with z e
  subst e
  peel h with t cut
  obtain rfl := Option.some.inj (same h)
  have start := usize_ok (x := a) (by cases r <;> simp at keep; subst keep; exact fits)
  unfold bald_binary_read.array_end at stop
  peel stop with o total
  pick stop with b e
  subst e
  obtain ⟨sum,le⟩ := range_ok stop
  have product := Usize.checked_mul_bv_spec n 4#usize
  rw [same total] at product
  have product : b.val = n.val*4 := product.2.1
  obtain ⟨_,_,eq⟩ := cut_ok cut
  refine ⟨by omega,?_⟩
  rw [eq,start]
  congr 1
  omega

/-- The sections that get a place. -/
def wanted (hs : List Shdr) (lld : Bool) (ids : List SectionId) : List SectionId := ids.filter fun id => lld || wordsIn hs id != 0

/-- What `places` returns. -/
structure Listing (d : List Std.U8) (hs : List Shdr) (lld : Bool) (ids : List SectionId) (ps : List Place) (words : Nat) : Prop where
  sections : ps.map (·.section) = wanted hs lld ids
  spaced : Spaced (wordsIn hs) ps 0 words
  stored : ∀ p ∈ ps, ∀ start, p.copy = some start → ∃ x, hs[p.section.val]? = some x ∧ Stored d x

theorem quotient {x n : Std.U64} (h : x / 4#u64 = ok n) : n.val = x.val/4 := by
  obtain ⟨z,eq,times⟩ := UScalar.div_spec x (y := 4#u64) (by decide)
  rw [eq] at h
  cases same h
  exact times

theorem fitted {a b c : Std.Usize} (h : lift (Std.Usize.wrapping_add a b) = ok c) (fits : a.val + b.val ≤ Std.Usize.max) :
    c.val = a.val + b.val := by
  rw [← same h,Std.Usize.wrapping_add_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits ?_)
  rw [UScalar.size_def]
  simp only [Std.Usize.max,Std.Usize.numBits_def]
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

/-- A sum at most the largest `usize`, with or without overflow checks. -/
macro "sum " h:ident " within " b:term : tactic =>
  `(tactic| first | exact ParseRun.plus $h | exact bald_input_parse.fitted $h $b)

theorem place_step {d : Slice Std.U8} {hs : Slice Shdr} {lld : Bool} {ids : Slice SectionId} {it ps words y} {k : Nat}
    (fits : ∀ x ∈ hs.val, x.sh_type.val = 17 → x.sh_size.val ≤ d.val.length)
    (groups : ∀ id ∈ ids.val, ∀ x, hs.val[id.val]? = some x → x.sh_type.val = 17)
    (roomy : ids.val.length * d.val.length ≤ Std.Usize.max) (at_ : it = ⟨ids,k⟩) (le : k ≤ ids.val.length)
    (inv : Listing d.val hs.val lld (ids.val.take k) ps.val words.val) (bound : words.val ≤ k * d.val.length)
    (h : places_loop.body (σ := σ) d hs lld it ps words = ok y) :
    (y = .done (ps,words) ∧ k = ids.val.length) ∨
      ∃ ps' words', y = .cont (⟨ids,k+1⟩,ps',words') ∧ k < ids.val.length ∧
        Listing d.val hs.val lld (ids.val.take (k+1)) ps'.val words'.val ∧ words'.val ≤ (k+1) * d.val.length := by
  subst at_
  unfold places_loop.body at h
  peel h with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨id,rfl,here,rfl⟩ := take_ok next
  · cases same h
    dsimp only at done
    exact .inl ⟨rfl,by omega⟩
  right
  dsimp only at here
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have more : ids.val.take (k+1) = ids.val.take k ++ [id] := by
    rw [List.take_add_one,here]; rfl
  peel h with i number_
  have number_ := number_ok number_
  peel h with x get
  have get := at_ok get
  rw [number_] at get
  peel h with q quot
  have quot := quotient quot
  peel h with n cast
  cases same cast
  have fit := fits x (List.mem_of_getElem? get) (groups id (List.mem_of_getElem? here) x get)
  have room := d.property
  have count : (UScalar.cast .Usize q : Std.Usize).val = x.sh_size.val/4 := by rw [narrowed (by omega),quot]
  have size : wordsIn hs.val id = x.sh_size.val/4 := by simp [wordsIn,get]
  have pushed : ∀ {copy : Option Std.Usize} {words' : Std.Usize} {ps' : alloc.vec.Vec Place},
      alloc.vec.Vec.push ps ({ «section» := id, copy } : Place) = ok ps' → (lld || wordsIn hs.val id != 0) = true →
      ((copy = none ∧ words' = words) ∨ (copy = some words ∧ Stored d.val x ∧ words'.val = words.val + x.sh_size.val/4)) →
      Listing d.val hs.val lld (ids.val.take (k+1)) ps'.val words'.val ∧ words'.val ≤ (k+1) * d.val.length := by
    intro copy words' ps' push keep which
    have grown : ps'.val = ps.val ++ [{ «section» := id, copy }] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · cases same push; simp
      · simp at push
    refine ⟨⟨?_,?_,?_⟩,by rw [Nat.succ_mul]; rcases which with ⟨_,rfl⟩ | ⟨_,_,e⟩ <;> omega⟩
    · rw [grown,more,List.map_append,inv.sections]
      simp [wanted,keep]
    · rw [grown]
      refine inv.spaced.add ?_
      rcases which with ⟨rfl,rfl⟩ | ⟨rfl,_,e⟩
      · rfl
      · exact ⟨rfl,by rw [size]; exact e.symm⟩
    · intro p mem start eq
      rw [grown] at mem
      rcases List.mem_append.mp mem with old | new
      · exact inv.stored p old start eq
      · obtain rfl := List.mem_singleton.mp new
        rcases which with ⟨rfl,_⟩ | ⟨_,stored,_⟩
        · cases eq
        · exact ⟨x,get,stored⟩
  have total : words.val + (UScalar.cast .Usize q : Std.Usize).val ≤ Std.Usize.max := by
    rw [count]
    have : (k+1) * d.val.length ≤ ids.val.length * d.val.length := Nat.mul_le_mul_right _ lt
    rw [Nat.succ_mul] at this
    omega
  rcases tested h with ⟨zero,h⟩ | ⟨some_,h⟩
  case' inl =>
    have none_ : x.sh_size.val/4 = 0 := by rw [← count,zero]; rfl
    rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  case' inl.inr =>
    cases same h
    refine ⟨ps,words,rfl,lt,⟨?_,inv.spaced,inv.stored⟩,by rw [Nat.succ_mul]; omega⟩
    rw [more,inv.sections]
    have no : lld = false := by simpa using no
    simp [wanted,size,none_,no]
  case' inl.inl => have keep : (lld || wordsIn hs.val id != 0) = true := by simp [yes]
  case' inr =>
    have keep : (lld || wordsIn hs.val id != 0) = true := by
      have : x.sh_size.val/4 ≠ 0 := fun e => some_ (UScalar.eq_of_val_eq (by rw [count,e]; rfl))
      simp [size,this]
  all_goals
    peel h with o1 found
    peel h with r chosen
    obtain ⟨it2,copy⟩ := r
    peel h with words' grown
    peel h with ps' push
    cases same h
    have which : it2 = ⟨ids,k+1⟩ ∧ (copy = none ∨ (copy = some words ∧ Stored d.val x)) := by
      cases o1 with
      | none => cases same chosen; exact ⟨rfl,.inl rfl⟩
      | some bytes =>
        peel chosen with b _b
        peel chosen with o2 aligned
        cases same chosen
        refine ⟨rfl,?_⟩
        rcases tested aligned with ⟨_,e⟩ | ⟨_,e⟩
        · cases same e; exact .inl rfl
        · cases same e
          have := (bytes_ok found).1
          rw [count] at this
          exact .inr ⟨rfl,this⟩
    obtain ⟨rfl,which⟩ := which
    refine ⟨ps',words',rfl,lt,pushed push keep ?_⟩
    rcases which with rfl | ⟨rfl,stored⟩
    · cases same grown; exact .inl ⟨rfl,rfl⟩
    · refine .inr ⟨rfl,stored,?_⟩
      rw [← count]
      replace grown := (tested grown).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,grown⟩ := grown
      sum grown within total

/-- `places` lists the groups in the order of the file, and gives each group that has to be copied its own part of the buffer. -/
theorem places_ok {hd : bald_input_parse_tables.Headers} {lld : Bool} {ids : Slice SectionId} {ps words}
    (fits : ∀ x ∈ hd.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ hd.data.val.length)
    (groups : ∀ id ∈ ids.val, ∀ x, hd.sections.val[id.val]? = some x → x.sh_type.val = 17)
    (roomy : ids.val.length * hd.data.val.length ≤ Std.Usize.max) (h : places (σ := σ) hd ids lld = ok (ps,words)) :
    Listing hd.data.val hd.sections.val lld ids.val ps.val words.val := by
  unfold places at h
  dsimp only at h
  peel h with it into
  cases same into
  unfold places_loop at h
  refine loop_ok (Inv := fun x => ∃ k, x.1 = ⟨ids,k⟩ ∧ k ≤ ids.val.length ∧
      Listing hd.data.val hd.sections.val lld (ids.val.take k) x.2.1.val x.2.2.val ∧ x.2.2.val ≤ k * hd.data.val.length)
    (left := fun x => ids.val.length - x.1.i) (Post := fun r => Listing hd.data.val hd.sections.val lld ids.val r.1.val r.2.val)
    ?_ ?_ _ _ ⟨0,rfl,Nat.zero_le _,⟨by simp [wanted,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [Spaced,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩,by simp⟩ h
  · rintro ⟨it,ps,words⟩ y ⟨k,at_,le,inv,bound⟩ step
    obtain ⟨e,_⟩ | ⟨ps',words',e,lt,new,more⟩ := place_step fits groups roomy at_ le inv bound step
    · cases e
    · cases e
      cases at_
      exact ⟨⟨k+1,rfl,lt,new,more⟩,by dsimp only at *; omega⟩
  · rintro ⟨it,ps,words⟩ y ⟨k,at_,le,inv,bound⟩ step
    obtain ⟨e,last⟩ | ⟨_,_,e,_⟩ := place_step fits groups roomy at_ le inv bound step
    · cases e
      rw [last,List.take_length] at inv
      exact inv
    · cases e

/-- A list after a write of a whole part. -/
theorem written {T : Type} {l s : List T} {i : Nat} (fits : i + s.length ≤ l.length) (j : Nat) :
    (l.setSlice! i s)[j]? = if i ≤ j ∧ j < i + s.length then s[j-i]? else l[j]? := by
  unfold List.setSlice!
  have n : min s.length (l.length - i) = s.length := by omega
  simp only [n,List.take_length,List.append_assoc]
  rw [List.getElem?_append,List.length_take]
  by_cases a : j < i
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),List.getElem?_take,ite_eq_left a]
  · rw [ite_eq_right (by omega),List.getElem?_append]
    by_cases b : j < i + s.length
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),List.getElem?_drop]
      congr 1; omega

theorem bytes_none {d : Slice Std.U8} {off : Std.U64} {n : Std.Usize} (h : group_bytes d off n = ok none) :
    d.val.length < off.val + n.val*4 := by
  have room := d.property
  unfold group_bytes at h
  peel h with r fits
  peel h with o keep
  peel h with cf go
  rcases tried.mp go with ⟨a,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have start := usize_ok (x := a) (by cases r <;> simp at keep; subst keep; exact fits)
    peel h with o stop
    peel h with cf go
    rcases tried.mp go with ⟨z,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · peel h with t cut
      cases same h
    · unfold bald_binary_read.array_end at stop
      peel stop with o total
      have product := Usize.checked_mul_bv_spec n 4#usize
      rw [same total] at product
      cases o with
      | none =>
        have product : Std.Usize.max < n.val*4 := by simpa using product
        omega
      | some b =>
        have product : b.val = n.val*4 := product.2.1
        peel stop with cf go
        cases same go
        have := range_none stop
        omega
  · cases r with
    | Ok a => simp at keep
    | Err e =>
      have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec off
      rw [fits] at spec
      simp only [WP.spec_ok] at spec
      by_cases le : off.val ≤ Usize.max
      · obtain ⟨_,eq,_⟩ := spec.1 le; cases eq
      · omega

/-- The words that the loop has copied. -/
def Copied (bytes : List Std.U8) (w : Slice (Std.Array Std.U8 4#usize)) (n : Nat)
    (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.Array Std.U8 4#usize)) × Slice Std.U32) : Prop :=
  ∃ k ≤ n, Before w k x.1 ∧ x.2.val.length = n ∧ ∀ i < k, ∃ v, x.2.val[i]? = some v ∧ v.val = unsigned (field bytes (i*4) 4)

theorem word_step {bytes : List Std.U8} {w : Slice (Std.Array Std.U8 4#usize)} {n : Nat} (len : w.val.length = n)
    (each_ : ∀ (i : Nat) x, w.val[i]? = some x → x.val = field bytes (i*4) 4) : ∀ x y, Copied bytes w n x →
    (match x with | (it,out) => copy_words_loop.body it out) = ok (.cont y) → Copied bytes w n y ∧ n - y.1.count.val < n - x.1.count.val := by
  rintro ⟨it,o⟩ y ⟨k,le,here,size,inv⟩ step
  simp only [copy_words_loop.body] at step
  peel step with r next
  obtain ⟨e,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,this,there⟩ := next_ok here next
  · simp at step
  peel step with v conv
  peel step with o' wrote
  cases same step
  have lt := (List.getElem?_eq_some_iff.mp this).1
  have new := slot_ok wrote
  refine ⟨⟨k+1,by omega,there,by dsimp only at *; rw [new.2,List.length_set,size],fun j small => ?_⟩,?_⟩
  · dsimp only at *
    rw [new.2,put new.1]
    by_cases e : i.val = j
    · refine ⟨v,by simp [e],?_⟩
      rw [← same conv,Stub.word32,each_ _ _ this,← pos,e]
    · obtain ⟨v',get,is⟩ := inv j (by omega)
      exact ⟨v',by simp [e,get],is⟩
  · have a := here.2
    have b := there.2
    dsimp only at *
    omega

theorem copy_words_ok {bytes : Slice Std.U8} {out r : Slice Std.U32} {n : Nat} (whole : bytes.val.length = n*4) (fits : n ≤ out.val.length)
    (h : copy_words bytes out = ok r) : r.val.length = out.val.length ∧
      (∀ i < n, ∃ v, r.val[i]? = some v ∧ v.val = unsigned (field bytes.val (i*4) 4)) ∧ ∀ i, n ≤ i → r.val[i]? = out.val[i]? := by
  unfold copy_words at h
  peel h with p parts
  obtain ⟨w,rest⟩ := p
  unfold core.slice.Slice.as_chunks at parts
  replace parts := (tested parts).resolve_left fun ⟨no,_⟩ => by simp at no
  obtain ⟨_,parts⟩ := parts
  cases same parts
  dsimp only at h
  peel h with c cut
  obtain ⟨part,back⟩ := c
  simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at cut
  replace cut := (tested cut).resolve_right fun ⟨_,no⟩ => by simp at no
  obtain ⟨_,cut⟩ := cut
  cases same cut
  peel h with i1 iter
  peel h with it enum
  peel h with done loop
  cases same h
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have count : bytes.val.length / 4 = n := by omega
  generalize wd : (Slice.from (List.ofFn _) _ : Slice (Std.Array Std.U8 4#usize)) = w at *
  have len : w.val.length = n := by rw [← wd]; simp [count]
  have each_ : ∀ (i : Nat) x, w.val[i]? = some x → x.val = field bytes.val (i*4) 4 := by
    intro i x here
    rw [← wd] at here
    simp only [Slice.from_val,List.getElem?_ofFn] at here
    split at here
    · cases here; simp [field]
    · cases here
  have at_ : Before w 0 it := by
    cases same iter
    cases same enum
    exact ⟨rfl,rfl⟩
  have whole_ : done.val.length = n ∧ ∀ i < n, ∃ v, done.val[i]? = some v ∧ v.val = unsigned (field bytes.val (i*4) 4) := by
    unfold copy_words_loop at loop
    refine loop_ok (Inv := Copied bytes.val w n)
      (left := fun x => n - x.1.count.val)
      (Post := fun o => o.val.length = n ∧ ∀ i < n, ∃ v, o.val[i]? = some v ∧ v.val = unsigned (field bytes.val (i*4) 4))
      (word_step len each_) ?_ _ _ ⟨0,Nat.zero_le _,at_,by simp [List.slice,len]; omega,fun i lt => absurd lt (Nat.not_lt_zero i)⟩ loop
    · rintro ⟨it,o⟩ z ⟨k,le,here,size,inv⟩ step
      simp only [copy_words_loop.body] at step
      peel step with r next
      obtain ⟨e,it'⟩ := r
      obtain ⟨rfl,done_⟩ | ⟨i,x,rfl,pos,this,there⟩ := next_ok here next
      · cases same step
        exact ⟨size,fun i lt => inv i (by omega)⟩
      · peel step with v conv
        peel step with o' wrote
        simp at step
  obtain ⟨size,words⟩ := whole_
  have at_ (i : Nat) : (out.val.setSlice! 0 done.val)[i]? = if i < n then done.val[i]? else out.val[i]? := by
    rw [written (by omega),size]; simp
  refine ⟨by simp,fun i lt => ?_,fun i le => ?_⟩
  · obtain ⟨v,get,is⟩ := words i lt
    exact ⟨v,by simp only [Slice.from_val]; rw [at_,ite_eq_left lt,get],is⟩
  · simp only [Slice.from_val]; rw [at_,ite_eq_right (by omega)]

/-- The words of this place are in the buffer. -/
def Right (d : Slice Std.U8) (hs : List Shdr) (out : List Std.U32) (hi : Nat) (p : Place) : Prop :=
  ∀ start, p.copy = some start → ∃ x, hs[p.section.val]? = some x ∧ Stored d.val x ∧ start.val + x.sh_size.val/4 ≤ hi ∧
    ∀ i < x.sh_size.val/4, ∃ v, out[start.val+i]? = some v ∧ v.val = unsigned (field d.val (x.sh_offset.val+i*4) 4)

theorem copy_step {d : Slice Std.U8} {hs : Slice Shdr} {ps : Slice Place} {it out y} {k mid : Nat}
    (fits : ∀ p ∈ ps.val, ∀ x, hs.val[p.section.val]? = some x → x.sh_size.val ≤ d.val.length)
    (stored : ∀ p ∈ ps.val, ∀ start, p.copy = some start → ∃ x, hs.val[p.section.val]? = some x ∧ Stored d.val x)
    (at_ : it = ⟨ps,k⟩) (rest : Spaced (wordsIn hs.val) (ps.val.drop k) mid out.val.length)
    (inv : ∀ p ∈ ps.val.take k, Right d hs.val out.val mid p)
    (h : copies_loop.body d hs it out = ok y) :
    (y = .done out ∧ ps.val.length ≤ k) ∨ ∃ out' mid', y = .cont (⟨ps,k+1⟩,out') ∧ k < ps.val.length ∧ out'.val.length = out.val.length ∧
      Spaced (wordsIn hs.val) (ps.val.drop (k+1)) mid' out.val.length ∧ ∀ p ∈ ps.val.take (k+1), Right d hs.val out'.val mid' p := by
  subst at_
  unfold copies_loop.body at h
  peel h with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨p,rfl,here,rfl⟩ := take_ok next
  · cases same h
    exact .inl ⟨rfl,done⟩
  right
  dsimp only at here
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
  have mem := List.mem_of_getElem? here
  have more : ps.val.take (k+1) = ps.val.take k ++ [p] := by rw [List.take_add_one,here]; rfl
  rw [List.drop_eq_getElem_cons lt,eq] at rest
  unfold Spaced at rest
  peel h with i number_
  have number_ := number_ok number_
  peel h with x get
  have get := at_ok get
  rw [number_] at get
  cases c : p.copy with
  | none =>
    rw [c] at h rest
    cases same h
    refine ⟨out,mid,rfl,lt,rfl,rest,fun q mq => ?_⟩
    rw [more] at mq
    rcases List.mem_append.mp mq with old | new
    · exact inv q old
    · obtain rfl := List.mem_singleton.mp new
      intro start e; rw [c] at e; cases e
  | some start =>
    rw [c] at h rest
    obtain ⟨begins,rest⟩ := rest
    have size : wordsIn hs.val p.section = x.sh_size.val/4 := by simp [wordsIn,get]
    rw [size] at rest
    have top := rest.le
    obtain ⟨x',get',inside⟩ := stored p mem start c
    cases get.symm.trans get'
    dsimp only at h
    peel h with q quot
    have quot := quotient quot
    peel h with n cast
    cases same cast
    have room := d.property
    have fit := fits p mem x get
    have count : (UScalar.cast .Usize q : Std.Usize).val = x.sh_size.val/4 := by rw [narrowed (by omega),quot]
    peel h with o found
    cases o with
    | none =>
      have := bytes_none found
      rw [count] at this
      unfold Stored at inside
      omega
    | some bytes =>
      obtain ⟨_,whole⟩ := bytes_ok found
      rw [count] at whole
      dsimp only at h
      peel h with c' cut
      obtain ⟨tail_,back⟩ := c'
      simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at cut
      replace cut := (tested cut).resolve_right fun ⟨_,no⟩ => by simp at no
      obtain ⟨_,cut⟩ := cut
      cases same cut
      peel h with s3 copied
      cases same h
      obtain ⟨length,new,old⟩ := copy_words_ok (n := x.sh_size.val/4) (by
        rw [whole]; simp only [field,List.length_take,List.length_drop]; unfold Stored at inside; omega) (by simp; omega) copied
      have drop_ : (out.drop start).val = out.val.drop start.val := by simp
      rw [drop_] at length old
      rw [List.length_drop] at length
      have at_ (j : Nat) : (out.val.setSlice! start.val s3.val)[j]? = if start.val ≤ j ∧ j < out.val.length then s3.val[j-start.val]? else out.val[j]? := by
        rw [written (by omega),length]
        congr 2
        simp only [eq_iff_iff]; omega
      refine ⟨_,_,rfl,lt,by simp,rest,fun q mq => ?_⟩
      simp only [Slice.from_val]
      rw [more] at mq
      rcases List.mem_append.mp mq with before | now
      · intro start' e
        obtain ⟨x',get',inside',top',words⟩ := inv q before start' e
        refine ⟨x',get',inside',by omega,fun i less => ?_⟩
        obtain ⟨v,here',is⟩ := words i less
        exact ⟨v,by rw [at_,ite_eq_right (by omega),here'],is⟩
      · obtain rfl := List.mem_singleton.mp now
        intro start' e
        cases c.symm.trans e
        refine ⟨x,get,inside,by omega,fun i less => ?_⟩
        obtain ⟨v,here',is⟩ := new i less
        refine ⟨v,by rw [at_,ite_eq_left (by omega),← here']; congr 1; omega,?_⟩
        rw [is,whole,field_field _ _ _ _ _ (by omega)]

omit [Calls σ] in
/-- `copies` fills the part of each group with the words of its section. -/
theorem copies_ok {storage} {hd : bald_input_parse_tables.Headers} {lld ids} {ps : Slice Place} {words : Std.Usize} {out}
    (fits : ∀ x ∈ hd.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ hd.data.val.length)
    (groups : ∀ id ∈ ids, ∀ x, hd.sections.val[id.val]? = some x → x.sh_type.val = 17)
    (placed : Listing hd.data.val hd.sections.val lld ids ps.val words.val)
    (h : copies (σ := σ) storage hd ps words = ok out) : out.val.length = words.val ∧
      ∀ p ∈ ps.val, Right hd.data hd.sections.val out.val words.val p := by
  have member (p) (mem : p ∈ ps.val) : p.section ∈ ids := by
    have : p.section ∈ ps.val.map (·.section) := List.mem_map_of_mem mem
    rw [placed.sections] at this
    exact (List.mem_filter.mp this).1
  unfold copies at h
  rcases tested h with ⟨zero,h⟩ | ⟨_,h⟩
  · subst zero
    cases same h
    have nothing : ∀ {l : List Place} {lo}, Spaced (wordsIn hd.sections.val) l lo lo → ∀ p ∈ l, ∀ start, p.copy = some start →
        start.val = lo ∧ wordsIn hd.sections.val p.section = 0 := by
      intro l
      induction l with
      | nil => intro _ _ p mem; cases mem
      | cons q l ih =>
        intro lo s p mem start e
        unfold Spaced at s
        cases c : q.copy with
        | none =>
          rw [c] at s
          rcases List.mem_cons.mp mem with rfl | mem
          · rw [c] at e; cases e
          · exact ih s p mem start e
        | some b =>
          rw [c] at s
          obtain ⟨b_,s⟩ := s
          have none_ : wordsIn hd.sections.val q.section = 0 := by have := s.le; omega
          rw [none_] at s
          rcases List.mem_cons.mp mem with rfl | mem
          · cases c.symm.trans e; exact ⟨b_,none_⟩
          · exact ih s p mem start e
    refine ⟨by simp [Std.Array.to_slice,Std.Array.empty],fun p mem start e => ?_⟩
    obtain ⟨x,get,inside⟩ := placed.stored p mem start e
    obtain ⟨a,b⟩ := nothing placed.spaced p mem start e
    have b : x.sh_size.val/4 = 0 := by simpa [wordsIn,get] using b
    refine ⟨x,get,inside,by rw [a,b]; simp,fun i lt => by omega⟩
  · peel h with blank zeros
    peel h with it into
    cases same into
    have size : blank.val.length = words.val := by cases same zeros; simp
    unfold copies_loop at h
    refine loop_ok (Inv := fun x => ∃ k mid, x.1 = ⟨ps,k⟩ ∧ x.2.val.length = words.val ∧
        Spaced (wordsIn hd.sections.val) (ps.val.drop k) mid words.val ∧ ∀ p ∈ ps.val.take k, Right hd.data hd.sections.val x.2.val mid p)
      (left := fun x => ps.val.length - x.1.i)
      (Post := fun o => o.val.length = words.val ∧ ∀ p ∈ ps.val, Right hd.data hd.sections.val o.val words.val p)
      ?_ ?_ _ _ ⟨0,0,rfl,size,by simpa using placed.spaced,by simp⟩ h
    all_goals
      rintro ⟨it,o⟩ y ⟨k,mid,at_,len,rest,inv⟩ step
      dsimp only at at_ len rest inv
      have next_ := copy_step (fun p mem x get => fits x (List.mem_of_getElem? get) (groups _ (member p mem) x get)) placed.stored
        at_ (len.symm ▸ rest) inv step
    · obtain ⟨e,_⟩ | ⟨o',mid',e,lt,len',rest,inv⟩ := next_
      · cases e
      · cases e
        cases at_
        exact ⟨⟨k+1,mid',rfl,len'.trans len,len ▸ rest,inv⟩,by dsimp only; omega⟩
    · obtain ⟨e,le⟩ | ⟨_,_,e,_⟩ := next_
      · cases e
        rw [List.drop_eq_nil_of_le le] at rest
        have rest : mid = words.val := rest
        subst rest
        rw [List.take_of_length_le le] at inv
        exact ⟨len,inv⟩
      · cases e

#print axioms copies_ok
end bald_input_parse
