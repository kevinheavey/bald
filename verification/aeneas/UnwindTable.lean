import UnwindBytes

/-! The table that the shipped writer makes for any sound division of its
entries into pages is the one that the reference reads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table UnwindBytes
open MachoLink.Tables (file)
open MachoLink.Tables.Unwinding (Stored Page Group bytes bytes_cons bytes_append bytes_length short first lsdaFields
  pageFields heads heads_length rowsOf table hasLsda)
namespace UnwindTable

set_option linter.unusedSimpArgs false

def entry (e : Item) : Stored := ⟨e.func_off.val,e.encoding.val,e.lsda_off.map (·.val)⟩

theorem entry_fits (e : Item) : (entry e).Fits := by
  refine ⟨e.func_off.hBounds,e.encoding.hBounds,?_⟩
  intro a h
  simp only [entry,Option.mem_def,Option.map_eq_some_iff] at h
  obtain ⟨v,_,rfl⟩ := h
  exact v.hBounds

def view : write.Page → Page
  | .Regular _ => .regular
  | .Compressed own numbers => .compressed (own.val.map (·.val)) (numbers.val.map (·.val))

def count : write.Page → Nat
  | .Regular n => n.val
  | .Compressed _ numbers => numbers.val.length

/-- A page and its entries, the first of `es`. -/
def group (es : List Item) (p : write.Page) : Group := ((es.take (count p)).map entry,view p)

def cut : List Item → List write.Page → List Group
  | _, [] => []
  | es, p :: ps => group es p :: cut (es.drop (count p)) ps

/-- The pages hold all entries, each has some, and each can hold its own. -/
def Divides (common : List Nat) : List Item → List write.Page → Prop
  | es, [] => es = []
  | es, p :: ps => 0 < count p ∧ count p ≤ es.length ∧ (group es p).Fits common ∧
    Divides common (es.drop (count p)) ps

theorem rows_cut {common : List Nat} : ∀ {es : List Item} {ps : List write.Page}, Divides common es ps →
    rowsOf (cut es ps) = es.map entry
  | es, [], h => by rw [show es = [] from h]; rfl
  | es, p :: ps, ⟨_,_,_,h⟩ => by
    have := rows_cut h
    simp only [rowsOf] at this
    simp only [cut,rowsOf,List.flatMap_cons,this,group]
    rw [← List.map_append,List.take_append_drop]

theorem cut_length : ∀ (es : List Item) (ps : List write.Page), (cut es ps).length = ps.length
  | _, [] => rfl
  | es, p :: ps => by simp [cut,cut_length (es.drop (count p)) ps]

theorem group_length {es : List Item} {p : write.Page} (h : count p ≤ es.length) : (group es p).1.length = count p := by
  simp [group,h]

/-! Rows of a page -/

theorem regular_rows (s : Slice Item) : Writes (write.regular_rows · s)
    (bytes ((s.val.map entry).flatMap fun r => [(4,r.start),(4,r.code)])) := by
  have := writes_each (body := fun p => write.regular_rows_loop.body p.1 p.2)
    (w := fun e out => write.pair out e.func_off e.encoding) (fun e => pair e.func_off e.encoding)
    (fun it out run => Straight.pass run _) (fun it t x out run => Straight.pass run _) s
  have e : bytes ((s.val.map entry).flatMap fun r => [(4,r.start),(4,r.code)]) =
      s.val.flatMap fun e => bytes [(4,e.func_off.val),(4,e.encoding.val)] := by
    simp [bytes,List.flatMap_map,List.flatMap_assoc,entry]
  rw [e]
  exact this.of fun out => Straight.pass (x := (⟨s,0⟩ : Iter _)) rfl _

theorem lsda_list (s : Slice Item) : Writes (write.lsda_list · s) (bytes (lsdaFields (s.val.map entry))) := by
  have := writes_each (body := fun p => write.lsda_list_loop.body p.1 p.2)
    (w := fun e out => match e.lsda_off with
      | none => ok out
      | some a => write.pair out e.func_off a)
    (f := fun e => bytes (lsdaFields [entry e]))
    (fun e => by
      cases h : e.lsda_off with
      | none => simpa [lsdaFields,entry,h,bytes] using Writes.none
      | some a => simpa [lsdaFields,entry,h] using pair e.func_off a)
    (fun it out run => Straight.pass run _) (fun it t x out run => by
      refine (Straight.pass run _).trans ?_
      obtain ⟨at_,code,_ | a⟩ := x
      · exact (Straight.pass (x := out) rfl fun out => ok (cont (t,out))).symm
      · rfl) s
  have e : bytes (lsdaFields (s.val.map entry)) = s.val.flatMap fun e => bytes (lsdaFields [entry e]) := by
    simp [bytes,lsdaFields,List.flatMap_map,List.flatMap_assoc]
  rw [e]
  exact this.of fun out => Straight.pass (x := (⟨s,0⟩ : Iter _)) rfl _

/-- An encoding's number above the distance from the first function. -/
theorem row (i : Std.U8) (d : Std.U32) (h : d.val < 2^24) :
    (⟨(core.convert.num.FromU32U8.from i).bv <<< 24⟩ ||| d : Std.U32).val = i.val * 2^24 + d.val := by
  have small : i.val < 2^8 := i.hBounds
  have shifted : (⟨(core.convert.num.FromU32U8.from i).bv <<< 24⟩ : Std.U32).val = 2^24 * i.val := by
    change BitVec.toNat _ = _
    rw [BitVec.toNat_shiftLeft]
    change ((core.convert.num.FromU32U8.from i).val <<< 24) % 2 ^ 32 = _
    have : (core.convert.num.FromU32U8.from i).val = i.val := by simp
    rw [this,Nat.shiftLeft_eq]; omega
  rw [UScalar.val_or,shifted,← Nat.two_pow_add_eq_or_of_lt h]
  omega

theorem compressed_loop (f : Std.U32) : ∀ (es : List Item) (ns : List Std.U8) (a : Iter Item) (b : Iter Std.U8),
    left a = es → left b = ns → (∀ x ∈ es.zip ns, f.val ≤ x.1.func_off.val ∧ x.1.func_off.val - f.val < 2^24) →
    Writes (fun out => write.compressed_rows_loop ⟨a,b⟩ out f)
      (bytes (((es.map entry).zip (ns.map (·.val))).map (short f.val)))
  | [], ns, a, b, ha, _, _ => by
    intro out _
    refine ⟨out,?_,by simp [bytes]⟩
    dsimp only
    rw [write.compressed_rows_loop,loop.eq_def]
    simp [write.compressed_rows_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      next_none ha]
  | e :: es, [], a, b, ha, hb, _ => by
    intro out _
    obtain ⟨t,run,_⟩ := next_some ha
    refine ⟨out,?_,by simp [bytes]⟩
    dsimp only
    rw [write.compressed_rows_loop,loop.eq_def]
    simp [write.compressed_rows_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      run,next_none hb]
  | e :: es, n :: ns, a, b, ha, hb, near => by
    obtain ⟨t,runa,ha⟩ := next_some ha
    obtain ⟨u,runb,hb⟩ := next_some hb
    have ⟨low,high⟩ := near (e,n) (by simp)
    dsimp only at low high
    obtain ⟨d,sub,wsub,is⟩ := Straight.minus32 e.func_off f low
    have rest := compressed_loop f es ns t u ha hb fun x m => near x (by simp [m])
    have all := (w32 (⟨(core.convert.num.FromU32U8.from n).bv <<< 24⟩ ||| d)).seq rest
    rw [row n d (by omega),is,← bytes_append] at all
    have same : bytes ((((e :: es).map entry).zip ((n :: ns).map (·.val))).map (short f.val)) =
        bytes ([(4,n.val * 2^24 + (e.func_off.val - f.val))] ++
          ((es.map entry).zip (ns.map (·.val))).map (short f.val)) := by
      simp only [List.map_cons,List.zip_cons_cons,short,entry,List.singleton_append]
    rw [same]
    refine all.of fun out => ?_
    have both : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter UnwindEntry) (core.iter.traits.iterator.IteratorSliceIter Std.U8)
        ⟨a,b⟩ = ok (some (e,n),⟨t,u⟩) := (Straight.pass runa _).trans (Straight.pass runb _)
    have shl := Straight.shl (core.convert.num.FromU32U8.from n) 24#i32 (by decide)
    have shl' := Straight.shlU32 (core.convert.num.FromU32U8.from n) 24#i32 (by decide)
    have body : write.compressed_rows_loop.body f ⟨a,b⟩ out =
        write.w32 out (⟨(core.convert.num.FromU32U8.from n).bv <<< 24⟩ ||| d) >>= fun out => ok (cont (⟨t,u⟩,out)) := by
      refine (Straight.pass both _).trans ?_
      simp only [uncurry,lift,bind_ok,bind_tc_ok,sub,wsub,shl,shl']
      rfl
    rw [write.compressed_rows_loop,loop.eq_def]
    change (write.compressed_rows_loop.body f ⟨a,b⟩ out >>= _) = _
    rw [body,bind_assoc_eq]
    simp only [bind_tc_ok]
    rfl

theorem compressed_rows (s : Slice Item) (ns : Slice Std.U8) (some : s.val ≠ [])
    (near : ∀ x ∈ (s.val.map entry).zip (ns.val.map (·.val)),
      first (s.val.map entry) ≤ x.1.start ∧ x.1.start - first (s.val.map entry) < 2^24) :
    Writes (write.compressed_rows · s ns)
      (bytes (((s.val.map entry).zip (ns.val.map (·.val))).map (short (first (s.val.map entry))))) := by
  obtain ⟨e,es,here⟩ := List.exists_cons_of_ne_nil some
  have start : first (s.val.map entry) = e.func_off.val := by simp [here,first,entry]
  rw [start] at near ⊢
  have at_ : Slice.index_usize s 0#usize = ok e := by simp [Slice.index_usize,here]
  refine (compressed_loop e.func_off s.val ns.val ⟨s,0⟩ ⟨ns,0⟩ rfl rfl ?_).of ?_
  · intro x mem
    refine near (entry x.1,x.2.val) ?_
    rw [List.zip_map]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  · intro out
    have zipped : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter UnwindEntry)
        (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.U8) (⟨s,0⟩ : Iter Item) ns = ok ⟨⟨s,0⟩,⟨ns,0⟩⟩ :=
      Straight.pass (x := (⟨ns,0⟩ : Iter _)) rfl _
    exact (Straight.pass at_ _).trans ((Straight.pass (x := (⟨s,0⟩ : Iter _)) rfl _).trans (Straight.pass zipped _))

/-! Sizes -/

theorem fields_length (g : List Stored) : (bytes (g.flatMap fun r => [(4,r.start),(4,r.code)])).length = 8 * g.length := by
  induction g with
  | nil => rfl
  | cons r g ih => rw [List.flatMap_cons,bytes_append,List.length_append,ih]; simp [bytes_length]; omega

/-- What a page takes, by its kind. -/
theorem group_size {common : List Nat} {es : List Item} {p : write.Page} (h : (group es p).Fits common)
    (fits : count p ≤ es.length) : (bytes (group es p).fields).length = match p with
      | .Regular n => 8 + 8 * n.val
      | .Compressed own numbers => 12 + 4 * numbers.val.length + 4 * own.val.length := by
  have size := group_length fits
  cases p with
  | Regular n =>
    change (bytes (pageFields (group es (.Regular n)).1)).length = _
    rw [pageFields,bytes_append,List.length_append,fields_length,size]
    simp [bytes_length,count]
  | Compressed own numbers =>
    rw [show group es (.Compressed own numbers) =
      ((group es (.Compressed own numbers)).1,.compressed (own.val.map (·.val)) (numbers.val.map (·.val))) from rfl,
      Group.fields]
    have words : ∀ {T : Type} (f : T → Nat × Nat) (l : List T), (∀ x, (f x).1 = 4) → (bytes (l.map f)).length = 4 * l.length := by
      intro T f l four
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons,bytes_length,List.sum_cons,four,List.length_cons] at ih ⊢; omega
    rw [bytes_append,bytes_append,List.length_append,List.length_append,words _ _ fun _ => rfl,List.length_zip,size]
    simp [bytes_length,count,List.map_map,Function.comp_def,Nat.mul_comm]
    omega

theorem page_size {common : List Nat} {es : List Item} {p : write.Page} (h : (group es p).Fits common)
    (fits : count p ≤ es.length) : ∃ z, write.Page.size p = ok z ∧ z.val = (bytes (group es p).fields).length := by
  have size := group_length fits
  rw [group_size h fits]
  cases p with
  | Regular n =>
    have small : (group es (.Regular n)).1.length < 2^16 := h
    have small : n.val < 2^16 := by rw [size] at small; exact small
    have wide : (UScalar.cast .U64 n).val = n.val := by simp
    obtain ⟨a,mul,wmul,isa⟩ := Straight.times64 8#u64 (UScalar.cast .U64 n) (by rw [wide]; scalar_tac)
    have isa : a.val = 8 * n.val := by rw [isa,wide]; rfl
    obtain ⟨c,add,wadd,isc⟩ := Straight.plus64 8#u64 a (by rw [isa]; scalar_tac)
    refine ⟨c,?_,by rw [isc,isa]; rfl⟩
    simp only [write.Page.size,lift,bind_ok,bind_tc_ok,mul,wmul,add,wadd]
  | Compressed own numbers =>
    obtain ⟨_,room,few,_⟩ := h
    have room : 12 + 4 * (group es (.Compressed own numbers)).1.length < 2^16 := room
    have small : 12 + 4 * numbers.val.length < 2^16 := by rw [size] at room; exact room
    have few : own.val.length < 2^16 := by simpa using few
    have ln : (alloc.vec.Vec.len numbers).val = numbers.val.length := by simp
    have lo : (alloc.vec.Vec.len own).val = own.val.length := by simp
    have wn : (UScalar.cast .U64 (alloc.vec.Vec.len numbers)).val = numbers.val.length := by simp
    have wo : (UScalar.cast .U64 (alloc.vec.Vec.len own)).val = own.val.length := by simp
    obtain ⟨a,mul,wmul,isa⟩ := Straight.times64 4#u64 _ (by rw [wn]; scalar_tac)
    have isa : a.val = 4 * numbers.val.length := by rw [isa,wn]; rfl
    obtain ⟨c,add,wadd,isc⟩ := Straight.plus64 12#u64 a (by rw [isa]; scalar_tac)
    have isc : c.val = 12 + 4 * numbers.val.length := by rw [isc,isa]; rfl
    obtain ⟨d,mul',wmul',isd⟩ := Straight.times64 4#u64 _ (by rw [wo]; scalar_tac)
    have isd : d.val = 4 * own.val.length := by rw [isd,wo]; rfl
    obtain ⟨e,add',wadd',ise⟩ := Straight.plus64 c d (by rw [isc,isd]; scalar_tac)
    refine ⟨e,?_,by rw [ise,isc,isd]⟩
    simp only [write.Page.size,lift,bind_ok,bind_tc_ok,mul,wmul,add,wadd,mul',wmul',add',wadd']

theorem lsdas_length (g : List Item) : (bytes (lsdaFields (g.map entry))).length = 8 * g.countP (·.lsda_off.isSome) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have split : lsdaFields ((e :: g).map entry) = lsdaFields [entry e] ++ lsdaFields (g.map entry) := by simp [lsdaFields]
    rw [split,bytes_append,List.length_append,ih,List.countP_cons]
    cases h : e.lsda_off <;> simp [lsdaFields,entry,h,bytes_length]; omega

theorem lsda_count (s : Slice Item) : ∃ n, write.lsda_count s = ok n ∧ n.val = s.val.countP (·.lsda_off.isSome) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  have most := List.countP_le_length (p := fun e : Item => e.lsda_off.isSome) (l := s.val)
  have := each (body := fun p => write.lsda_count_loop.body p.1 p.2)
    (fun xs (n : Std.Usize) => n.val + xs.countP (·.lsda_off.isSome) = s.val.countP (·.lsda_off.isSome))
    (fun n : Std.Usize => n.val = s.val.countP (·.lsda_off.isSome))
    (fun it n run h => ⟨n,Straight.pass run _,by simpa using h⟩)
    (fun it t x xs n run h => by
      rw [List.countP_cons] at h
      cases some : x.lsda_off with
      | none =>
        refine .inr ⟨n,(Straight.pass run _).trans ?_,by simpa [some] using h⟩
        simp [some]
      | some a =>
        simp only [some,Option.isSome_some,ite_true] at h
        obtain ⟨m,add,wadd,is⟩ := Straight.plusSize n 1#usize (by change n.val + 1 ≤ _; omega)
        have is : m.val = n.val + 1 := is
        refine .inr ⟨m,(Straight.pass run _).trans ?_,by omega⟩
        simp [some,add,wadd,lift])
    s.val ⟨s,0⟩ 0#usize rfl (by simp)
  obtain ⟨n,run,is⟩ := this
  exact ⟨n,(Straight.pass (x := (⟨s,0⟩ : Iter _)) rfl _).trans run,is⟩

/-! Pages -/

theorem page_count (p : write.Page) : ∃ n, write.Page.count p = ok n ∧ n.val = count p := by
  cases p with
  | Regular n => exact ⟨n,rfl,rfl⟩
  | Compressed own numbers => exact ⟨_,rfl,by simp [count]⟩

/-- The entries of a page, and those after it. -/
theorem parts (s : Slice Item) (p : write.Page) (fits : count p ≤ s.val.length) : ∃ n here after,
    write.Page.count p = ok n ∧ core.slice.Slice.split_at s n = ok (here,after) ∧
    here.val = s.val.take (count p) ∧ after.val = s.val.drop (count p) := by
  obtain ⟨n,run,is⟩ := page_count p
  obtain ⟨⟨here,after⟩,cut,_,_,a,b⟩ := Straight.result (core.slice.Slice.split_at.spec s n (by
    change n.val ≤ s.val.length; omega))
  exact ⟨n,here,after,run,cut,by rw [a,is],by rw [b,is]⟩

theorem half (n : Std.Usize) (h : n.val < 2^16) : (UScalar.cast .U16 n).val = n.val := by
  simp; omega

/-- One page's bytes, where `offset` is that of a compressed page's own encodings. -/
def writePage (p : write.Page) (here : Slice Item) (offset : Std.U16) (out : Bytes) : Result Bytes :=
  match p with
  | .Regular count => do
    let out ← write.w32 out bald_macho_types.UNWIND_SECOND_LEVEL_REGULAR
    let out ← write.w16 out 8#u16
    let out ← write.w16 out (UScalar.cast .U16 count)
    write.regular_rows out here
  | .Compressed own numbers => do
    let out ← write.w32 out bald_macho_types.UNWIND_SECOND_LEVEL_COMPRESSED
    let out ← write.w16 out 12#u16
    let out ← write.w16 out (UScalar.cast .U16 (alloc.vec.Vec.len numbers))
    let out ← write.w16 out offset
    let out ← write.w16 out (UScalar.cast .U16 (alloc.vec.Vec.len own))
    let out ← write.compressed_rows out here (alloc.vec.Vec.deref numbers)
    write.words out (alloc.vec.Vec.deref own)

theorem page {common : List Nat} (es here : Slice Item) (p : write.Page) (good : (group es.val p).Fits common)
    (some : 0 < count p) (fits : count p ≤ es.val.length) (is : here.val = es.val.take (count p)) (offset : Std.U16)
    (at_ : ∀ own numbers, p = .Compressed own numbers → offset.val = 12 + 4 * numbers.val.length) :
    Writes (writePage p here offset) (bytes (group es.val p).fields) := by
  have size := group_length fits
  have rows : (group es.val p).1 = here.val.map entry := by rw [is]; rfl
  cases p with
  | Regular n =>
    have small : (group es.val (.Regular n)).1.length < 2^16 := good
    rw [size] at small
    have all := (w32 bald_macho_types.UNWIND_SECOND_LEVEL_REGULAR).seq ((w16 8#u16).seq
      ((w16 (UScalar.cast .U16 n)).seq (regular_rows here)))
    rw [half n small,← bytes_append,← bytes_append,← bytes_append] at all
    have e : (group es.val (.Regular n)).fields = pageFields (here.val.map entry) := by rw [← rows]; rfl
    rw [e,pageFields,← rows,size,rows]
    have two : bald_macho_types.UNWIND_SECOND_LEVEL_REGULAR.val = 2 := by simp [bald_macho_types.UNWIND_SECOND_LEVEL_REGULAR]
    rw [two] at all
    exact all
  | Compressed own numbers =>
    obtain ⟨_,room,few,_,near⟩ := good
    have room : 12 + 4 * (group es.val (.Compressed own numbers)).1.length < 2^16 := room
    have small : numbers.val.length < 2^16 := by rw [size] at room; change 12 + 4 * numbers.val.length < _ at room; omega
    have few : own.val.length < 2^16 := by simpa using few
    have near : ∀ x ∈ (here.val.map entry).zip (numbers.val.map (·.val)), _ := fun x mem => near x (by rw [← rows] at mem; exact mem)
    have start : first ((es.val.take (count (.Compressed own numbers))).map entry) = first (here.val.map entry) := by rw [is]
    rw [start] at near
    have near' : ∀ x ∈ (here.val.map entry).zip ((alloc.vec.Vec.deref numbers).val.map (·.val)),
        first (here.val.map entry) ≤ x.1.start ∧ x.1.start - first (here.val.map entry) < 2^24 :=
      fun x mem => (near x (by rw [deref_val] at mem; exact mem)).2.2
    have all := (w32 bald_macho_types.UNWIND_SECOND_LEVEL_COMPRESSED).seq ((w16 12#u16).seq
      ((w16 (UScalar.cast .U16 (alloc.vec.Vec.len numbers))).seq ((w16 offset).seq
      ((w16 (UScalar.cast .U16 (alloc.vec.Vec.len own))).seq
      ((compressed_rows here (alloc.vec.Vec.deref numbers) (by
        intro none
        rw [is,List.take_eq_nil_iff] at none
        rcases none with none | none
        · omega
        · rw [none] at fits; simp at fits; omega) near').seq (words (alloc.vec.Vec.deref own)))))))
    rw [half _ (by simpa using small),half _ (by simpa using few),at_ own numbers rfl] at all
    simp only [← bytes_append] at all
    have e : (group es.val (.Compressed own numbers)).fields = Group.fields (here.val.map entry,view (.Compressed own numbers)) := by
      rw [← rows]; rfl
    have long : (here.val.map entry).length = numbers.val.length := by rw [← rows,size]; rfl
    have three : bald_macho_types.UNWIND_SECOND_LEVEL_COMPRESSED.val = 3 := by
      simp [bald_macho_types.UNWIND_SECOND_LEVEL_COMPRESSED]
    rw [three] at all
    rw [e]
    have lists : [(4,3),(2,12),(2,(here.val.map entry).length),(2,12+4*(here.val.map entry).length),
        (2,(own.val.map (·.val)).length)] ++
          (((here.val.map entry).zip (numbers.val.map (·.val))).map (short (first (here.val.map entry))) ++
            (own.val.map (·.val)).map (4,·)) =
        [(4,3)] ++ ([(2,12)] ++ ([(2,(alloc.vec.Vec.len numbers).val)] ++ ([(2,12 + 4 * numbers.val.length)] ++
          ([(2,(alloc.vec.Vec.len own).val)] ++
          (((here.val.map entry).zip (numbers.val.map (·.val))).map (short (first (here.val.map entry))) ++
            own.val.map fun v => (4,v.val)))))) := by
      simp [long]
    have fields : Group.fields (here.val.map entry,view (.Compressed own numbers)) = _ := lists
    rw [deref_val,deref_val] at all
    rw [fields]
    exact all

theorem page_bodies {common : List Nat} (es : Slice Item) (ps : Slice write.Page) (good : Divides common es.val ps.val) :
    Writes (write.page_bodies · es ps) ((cut es.val ps.val).flatMap fun g => bytes g.fields) := by
  intro out room
  obtain ⟨r,run,is⟩ := each (body := fun p => write.page_bodies_loop.body p.1 p.2.1 p.2.2)
    (fun qs (s : Bytes × Slice Item) => Divides common s.2.val qs ∧
      raw s.1.val ++ (cut s.2.val qs).flatMap (fun g => bytes g.fields) =
        raw out.val ++ (cut es.val ps.val).flatMap fun g => bytes g.fields)
    (fun r : Bytes => raw r.val = raw out.val ++ (cut es.val ps.val).flatMap fun g => bytes g.fields)
    (fun it s run h => ⟨s.1,Straight.pass run _,by simpa [cut] using h.2⟩)
    (fun it t p qs s run h => by
      obtain ⟨⟨some,fits,fit,rest⟩,same⟩ := h
      obtain ⟨n,here,after,counted,split,isHere,isAfter⟩ := parts s.2 p fits
      rw [cut,List.flatMap_cons] at same
      have size := congrArg List.length same
      simp only [List.length_append,raw_length] at size
      have offset : ∃ offset : Std.U16, (∀ own numbers, p = .Compressed own numbers →
          offset.val = 12 + 4 * numbers.val.length) ∧ write.page_bodies_loop.body it s.1 s.2 =
          writePage p here offset s.1 >>= fun out => ok (cont (t,out,after)) := by
        cases p with
        | Regular n' =>
          refine ⟨0#u16,(by intro _ _ h; cases h),(Straight.pass run _).trans ((Straight.pass counted _).trans
            ((Straight.pass split _).trans ?_))⟩
          simp only [uncurry,writePage,lift,step_eq,bind_ok,Std.bind_assoc]
        | Compressed own numbers =>
          have room : 12 + 4 * (group s.2.val (.Compressed own numbers)).1.length < 2^16 := fit.2.1
          rw [group_length fits] at room
          have small : 12 + 4 * numbers.val.length < 2^16 := room
          have len : (UScalar.cast .U16 (alloc.vec.Vec.len numbers)).val = numbers.val.length := by
            rw [half _ (by simp; omega)]; simp
          obtain ⟨a,mul,wmul,isa⟩ := times16 4#u16 (UScalar.cast .U16 (alloc.vec.Vec.len numbers)) (by
            rw [len]; change 4 * _ < _; omega)
          have isa : a.val = 4 * numbers.val.length := by rw [isa,len]; rfl
          obtain ⟨b,add,wadd,isb⟩ := plus16 12#u16 a (by rw [isa]; exact small)
          have isb : b.val = 12 + 4 * numbers.val.length := by rw [isb,isa]; rfl
          refine ⟨b,(by intro _ _ h; cases h; exact isb),(Straight.pass run _).trans ((Straight.pass counted _).trans
            ((Straight.pass split _).trans ?_))⟩
          simp only [uncurry,writePage,lift,step_eq,bind_ok,Std.bind_assoc,mul,wmul,add,wadd]
      obtain ⟨offset,at_,step⟩ := offset
      obtain ⟨r,written,is⟩ := page s.2 here p fit some fits isHere offset at_ s.1 (by omega)
      refine .inr ⟨(r,after),?_,by rw [isAfter]; exact rest,?_⟩
      · change write.page_bodies_loop.body it s.1 s.2 = _
        rw [step]
        exact Straight.pass written _
      · rw [is,isAfter,List.append_assoc]; exact same)
    ps.val ⟨ps,0⟩ (out,es) rfl ⟨good,rfl⟩
  exact ⟨r,(Straight.pass (x := (⟨ps,0⟩ : Iter _)) rfl _).trans run,is⟩

abbrev bodies (es : List Item) (ps : List write.Page) : List UInt8 := (cut es ps).flatMap fun g => bytes g.fields

theorem lsdas_split (es : List Item) (n : Nat) : (bytes (lsdaFields (es.map entry))).length =
    (bytes (lsdaFields ((es.take n).map entry))).length + (bytes (lsdaFields ((es.drop n).map entry))).length := by
  rw [lsdas_length,lsdas_length,lsdas_length,← Nat.mul_add,← List.countP_append,List.take_append_drop]

/-- The index before its last entry, and where the LSDA list then ends. -/
theorem index_loop {common : List Nat} (es : Slice Item) (ps : Slice write.Page) (out : Bytes) (page lsda finish : Std.U32)
    (good : Divides common es.val ps.val) (pages : page.val + (bodies es.val ps.val).length < 2^32)
    (lsdas : lsda.val + (bytes (lsdaFields (es.val.map entry))).length < 2^32)
    (room : out.val.length + 12 * (ps.val.length + 1) < 2^32) :
    ∃ r, write.index_loop ⟨ps,0⟩ out es page lsda = ok r ∧
      raw r.1.val ++ bytes [(4,finish.val),(4,0),(4,r.2.val)] =
        raw out.val ++ bytes (heads finish.val page.val lsda.val (cut es.val ps.val)) := by
  refine each (body := fun p => write.index_loop.body p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun qs (s : Bytes × Slice Item × Std.U32 × Std.U32) => Divides common s.2.1.val qs ∧
      s.2.2.1.val + (bodies s.2.1.val qs).length < 2^32 ∧
      s.2.2.2.val + (bytes (lsdaFields (s.2.1.val.map entry))).length < 2^32 ∧
      raw s.1.val ++ bytes (heads finish.val s.2.2.1.val s.2.2.2.val (cut s.2.1.val qs)) =
        raw out.val ++ bytes (heads finish.val page.val lsda.val (cut es.val ps.val)))
    (fun r : Bytes × Std.U32 => raw r.1.val ++ bytes [(4,finish.val),(4,0),(4,r.2.val)] =
        raw out.val ++ bytes (heads finish.val page.val lsda.val (cut es.val ps.val)))
    (fun it s run h => ⟨(s.1,s.2.2.2),Straight.pass run _,h.2.2.2⟩) ?_ ps.val ⟨ps,0⟩ (out,es,page,lsda) rfl
    ⟨good,pages,lsdas,rfl⟩
  intro it t p qs s run h
  obtain ⟨o,rest,pg,ls⟩ := s
  obtain ⟨⟨some,fits,fit,later⟩,pages,lsdas,same⟩ := h
  dsimp only at some fits fit later pages lsdas same
  obtain ⟨n,here,after,counted,split,isHere,isAfter⟩ := parts rest p fits
  have size := congrArg List.length same
  rw [cut,heads,bytes_append] at same
  simp only [List.length_append,raw_length,heads_length,cut_length,List.length_cons] at size
  rw [bodies,cut,List.flatMap_cons,List.length_append] at pages
  rw [lsdas_split _ (count p)] at lsdas
  obtain ⟨z,sized,isz⟩ := page_size fit fits
  obtain ⟨c,counts,isc⟩ := lsda_count here
  have low : (UScalar.cast .U32 z).val = z.val := by simp; omega
  have lsdaSize : (bytes (lsdaFields ((rest.val.take (count p)).map entry))).length = 8 * c.val := by
    rw [lsdas_length,isc,isHere]
  have lowc : (UScalar.cast .U32 c).val = c.val := by simp; omega
  obtain ⟨pg',add,wadd,ispg⟩ := Straight.plus32 pg (UScalar.cast .U32 z) (by rw [low,isz]; scalar_tac)
  obtain ⟨m,mul,wmul,ism⟩ := Straight.times32 8#u32 (UScalar.cast .U32 c) (by rw [lowc]; change 8 * c.val ≤ _; scalar_tac)
  have ism : m.val = 8 * c.val := by rw [ism,lowc]; rfl
  obtain ⟨ls',add',wadd',isls⟩ := Straight.plus32 ls m (by rw [ism]; scalar_tac)
  obtain ⟨e,hs,cons⟩ : ∃ e hs, here.val = e :: hs := List.exists_cons_of_ne_nil (by
    intro none
    have := congrArg List.length (isHere.symm.trans none)
    rw [List.length_take,List.length_nil] at this; omega)
  have zero : Slice.index_usize here 0#usize = ok e := by simp [Slice.index_usize,cons]
  have start : first (group rest.val p).1 = e.func_off.val := by
    rw [show (group rest.val p).1 = here.val.map entry by rw [isHere]; rfl,cons]; rfl
  obtain ⟨o1,w1,is1⟩ := w32 e.func_off o (by simp [bytes_length]; omega)
  obtain ⟨o2,w2,is2⟩ := w32 pg o1 (by rw [Writes.length is1]; simp [bytes_length]; omega)
  obtain ⟨o3,w3,is3⟩ := w32 ls o2 (by rw [Writes.length is2,Writes.length is1]; simp [bytes_length]; omega)
  have ispg : pg'.val = pg.val + (bytes (group rest.val p).fields).length := by rw [ispg,low,isz]
  refine .inr ⟨(o3,after,pg',ls'),?_,?_,?_,?_,?_⟩
  · refine (Straight.pass run _).trans ((Straight.pass counted _).trans ((Straight.pass split _).trans
      ((Straight.pass zero _).trans ((Straight.pass w1 _).trans ((Straight.pass w2 _).trans ((Straight.pass w3 _).trans
      ((Straight.pass sized _).trans ?_)))))))
    simp only [lift,step_eq,bind_ok,add,wadd,counts,mul,wmul,add',wadd']
  · rw [isAfter]; exact later
  · dsimp only
    rw [isAfter,ispg,bodies,Nat.add_assoc]; exact pages
  · rw [isAfter,isls,ism,← lsdaSize]; omega
  · rw [← same,is3,is2,is1,isAfter,ispg,isls,ism,← lsdaSize,start]
    simp only [List.append_assoc,group]
    simp [bytes,List.append_assoc]

theorem index {common : List Nat} (es : Slice Item) (ps : Slice write.Page) (page lsda finish : Std.U32)
    (good : Divides common es.val ps.val) (pages : page.val + (bodies es.val ps.val).length < 2^32)
    (lsdas : lsda.val + (bytes (lsdaFields (es.val.map entry))).length < 2^32) :
    Writes (write.index · es ps page lsda finish) (bytes (heads finish.val page.val lsda.val (cut es.val ps.val))) := by
  intro out room
  have size := room
  rw [heads_length,cut_length] at size
  obtain ⟨⟨o,ls⟩,run,same⟩ := index_loop es ps out page lsda finish good pages lsdas size
  dsimp only at same
  have long := congrArg List.length same
  simp only [List.length_append,raw_length,bytes_length (_ :: _)] at long
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at long
  obtain ⟨r,write,is⟩ := ((w32 finish).seq ((w32 0#u32).seq (w32 ls))) o (by
    simp only [← bytes_append,bytes_length]; simp; omega)
  refine ⟨r,?_,?_⟩
  · exact (Straight.pass (x := (⟨ps,0⟩ : Iter _)) rfl _).trans ((Straight.pass run _).trans write)
  · rw [is,← same]; simp [bytes]

/-! The whole table -/

theorem page_bound {common : List Nat} {es : List Item} {p : write.Page} (h : (group es p).Fits common)
    (fits : count p ≤ es.length) : (bytes (group es p).fields).length ≤ 2^20 := by
  have size := group_length fits
  rw [group_size h fits]
  cases p with
  | Regular n =>
    have small : (group es (.Regular n)).1.length < 2^16 := h
    rw [size] at small
    change n.val < _ at small
    dsimp only; omega
  | Compressed own numbers =>
    obtain ⟨_,room,few,_⟩ := h
    have room : 12 + 4 * (group es (.Compressed own numbers)).1.length < 2^16 := room
    rw [size] at room
    change 12 + 4 * numbers.val.length < _ at room
    have few : own.val.length < 2^16 := by simpa using few
    dsimp only; omega

theorem bodies_bound {common : List Nat} : ∀ {es : List Item} {ps : List write.Page}, Divides common es ps →
    (bodies es ps).length ≤ 2^20 * es.length ∧ ps.length ≤ es.length
  | es, [], _ => by simp [bodies,cut]
  | es, p :: ps, ⟨_,fits,fit,rest⟩ => by
    have one := page_bound fit fits
    have more := bodies_bound rest
    rw [List.length_drop] at more
    rw [bodies,cut,List.flatMap_cons,List.length_append,List.length_cons]
    have := more.1
    simp only [bodies] at this
    constructor <;> omega

theorem total {common : List Nat} (es : List Item) (ps : Slice write.Page) (start : Std.U64) (good : Divides common es ps.val)
    (room : start.val + (bodies es ps.val).length < 2^64) :
    ∃ n, write.write_loop ⟨ps,0⟩ start = ok n ∧ n.val = start.val + (bodies es ps.val).length := by
  refine each (body := fun p => write.write_loop.body p.1 p.2)
    (fun qs (n : Std.U64) => ∃ rest, Divides common rest qs ∧
      n.val + (bodies rest qs).length = start.val + (bodies es ps.val).length)
    (fun n : Std.U64 => n.val = start.val + (bodies es ps.val).length)
    (fun it n run h => ⟨n,Straight.pass run _,by obtain ⟨_,_,h⟩ := h; simpa [bodies,cut] using h⟩) ?_
    ps.val ⟨ps,0⟩ start rfl ⟨es,good,rfl⟩
  rintro it t p qs n run ⟨rest,⟨some,fits,fit,later⟩,same⟩
  obtain ⟨z,sized,is⟩ := page_size fit fits
  rw [bodies,cut,List.flatMap_cons,List.length_append,← is] at same
  obtain ⟨m,add,wadd,ism⟩ := Straight.plus64 n z (by scalar_tac)
  refine .inr ⟨m,(Straight.pass run _).trans ((Straight.pass sized _).trans ?_),_,later,by rw [ism,bodies]; omega⟩
  simp only [lift,step_eq,bind_ok,add,wadd]

theorem layout (c p n l : Std.U32) : ∃ r, write.Layout.new c p n l = ok r ∧
    r.personalities.val = 28 + 4 * c.val ∧ r.index.val = 28 + 4 * c.val + 4 * p.val ∧
    r.lsdas.val = 28 + 4 * c.val + 4 * p.val + 12 * (n.val + 1) ∧
    r.pages.val = 28 + 4 * c.val + 4 * p.val + 12 * (n.val + 1) + 8 * l.val := by
  have wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
  have small (x : Std.U32) : x.val < 2^32 := x.hBounds
  have sc := small c; have sp := small p; have sn := small n; have sl := small l
  obtain ⟨a,r1,w1,h1⟩ := Straight.times64 4#u64 (core.convert.num.FromU64U32.from c) (by rw [wide]; scalar_tac)
  have h1 : a.val = 4 * c.val := by rw [h1,wide]; rfl
  obtain ⟨b,r2,w2,h2⟩ := Straight.plus64 28#u64 a (by rw [h1]; scalar_tac)
  have h2 : b.val = 28 + 4 * c.val := by rw [h2,h1]; rfl
  obtain ⟨d,r3,w3,h3⟩ := Straight.times64 4#u64 (core.convert.num.FromU64U32.from p) (by rw [wide]; scalar_tac)
  have h3 : d.val = 4 * p.val := by rw [h3,wide]; rfl
  obtain ⟨e,r4,w4,h4⟩ := Straight.plus64 b d (by rw [h2,h3]; scalar_tac)
  obtain ⟨f,r5,w5,h5⟩ := Straight.plus64 (core.convert.num.FromU64U32.from n) 1#u64 (by rw [wide]; scalar_tac)
  have h5 : f.val = n.val + 1 := by rw [h5,wide]; rfl
  obtain ⟨g,r6,w6,h6⟩ := Straight.times64 12#u64 f (by rw [h5]; scalar_tac)
  have h6 : g.val = 12 * (n.val + 1) := by rw [h6,h5]; rfl
  obtain ⟨h,r7,w7,h7⟩ := Straight.plus64 e g (by rw [h4,h6,h2,h3]; scalar_tac)
  obtain ⟨i,r8,w8,h8⟩ := Straight.times64 8#u64 (core.convert.num.FromU64U32.from l) (by rw [wide]; scalar_tac)
  have h8 : i.val = 8 * l.val := by rw [h8,wide]; rfl
  obtain ⟨j,r9,w9,h9⟩ := Straight.plus64 h i (by rw [h7,h8,h4,h6,h2,h3]; scalar_tac)
  refine ⟨⟨b,e,h,j⟩,?_,h2,by rw [h4,h2,h3],by rw [h7,h4,h6,h2,h3],by rw [h9,h7,h8,h4,h6,h2,h3]⟩
  simp only [write.Layout.new,lift,step_eq,bind_ok,r1,w1,r2,w2,r3,w3,r4,w4,r5,w5,r6,w6,r7,w7,r8,w8,r9,w9]

theorem table_length (common personalities : List Nat) (finish : Nat) (groups : List Group) :
    (table common personalities finish groups).length = 28 + 4 * common.length + 4 * personalities.length +
      12 * (groups.length + 1) + (bytes (lsdaFields (rowsOf groups))).length +
      (groups.flatMap fun g => bytes g.fields).length := by
  have words : ∀ l : List Nat, (bytes (l.map (4,·))).length = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,bytes_length,List.sum_cons,List.length_cons] at ih ⊢; omega
  simp only [table,List.length_append,heads_length,words]
  simp [bytes_length]
  omega

abbrev made (es : List Item) (common : List Std.U32) (ps : List write.Page) (personalities : List Std.U32) (finish : Std.U32) :
    List UInt8 := table (common.map (·.val)) (personalities.map (·.val)) finish.val (cut es ps)

/-- The writer makes the reference's table, or refuses one that needs 4 GiB. -/
theorem table_written (es : Slice Item) (common : Slice Std.U32) (ps : Slice write.Page) (personalities : Slice Std.U32)
    (finish : Std.U32) (good : Divides (common.val.map (·.val)) es.val ps.val) (few : common.val.length ≤ 127)
    (entries : es.val.length ≤ 2^32) : ∃ r, write.write es common ps personalities finish = ok r ∧
      (((made es.val common.val ps.val personalities.val finish).length < 2^32 ∧
          ∃ out, r = .Ok out ∧ raw out.val = made es.val common.val ps.val personalities.val finish) ∨
        2^32 ≤ (made es.val common.val ps.val personalities.val finish).length ∧ r = .Err write.TOO_LARGE) := by
  have rows : rowsOf (cut es.val ps.val) = es.val.map entry := rows_cut good
  have long := table_length (common.val.map (·.val)) (personalities.val.map (·.val)) finish.val (cut es.val ps.val)
  rw [rows,lsdas_length,cut_length,List.length_map,List.length_map] at long
  change (made es.val common.val ps.val personalities.val finish).length = 28 + 4 * _ + 4 * _ + 12 * _ + 8 * _ + (bodies es.val ps.val).length at long
  have ⟨most,pagesMost⟩ := bodies_bound good
  have lsdasMost := List.countP_le_length (p := fun e : Item => e.lsda_off.isSome) (l := es.val)
  obtain ⟨c,counts,isc⟩ := lsda_count es
  have lp : (Slice.len personalities).val = personalities.val.length := by simp
  have ln : (Slice.len ps).val = ps.val.length := by simp
  have lc : (Slice.len common).val = common.val.length := by simp
  obtain ⟨r1,run1,ok1,err1⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len personalities))
  obtain ⟨r2,run2,ok2,err2⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len ps))
  obtain ⟨r3,run3,ok3,err3⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec c)
  have top : Std.U32.max = 2^32 - 1 := by scalar_tac
  rw [lp] at ok1 err1
  rw [ln] at ok2 err2
  by_cases s1 : Std.U32.max < personalities.val.length
  · have e := err1 s1
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass counts _).trans
      (Straight.pass run3 _))),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨pc,e,ispc⟩ := ok1 (by omega)
  subst e
  by_cases s2 : Std.U32.max < ps.val.length
  · have e := err2 s2
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass counts _).trans
      (Straight.pass run3 _))),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨nc,e,isnc⟩ := ok2 (by omega)
  subst e
  by_cases s3 : Std.U32.max < c.val
  · have e := err3 s3
    subst e
    exact ⟨_,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass counts _).trans
      (Straight.pass run3 _))),.inr ⟨by omega,rfl⟩⟩
  obtain ⟨lsc,e,islc⟩ := ok3 (by omega)
  subst e
  have isc' : (UScalar.cast .U32 (Slice.len common)).val = common.val.length := by simp; omega
  obtain ⟨l,laid,ispers,isindex,islsdas,ispages⟩ := layout (UScalar.cast .U32 (Slice.len common)) pc nc lsc
  rw [isc'] at ispers isindex islsdas ispages
  rw [ispc] at isindex islsdas ispages
  rw [isnc] at islsdas ispages
  rw [islc,isc] at ispages
  have smallp : personalities.val.length < 2^32 := by omega
  obtain ⟨n,summed,isn⟩ := total es.val ps l.pages good (by omega)
  have isn : n.val = (made es.val common.val ps.val personalities.val finish).length := by rw [isn,ispages,long]
  obtain ⟨r4,run4,ok4,err4⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec n)
  have bound : Slice.len common ≤ COMMON_ENCODINGS := by
    change (Slice.len common).val ≤ COMMON_ENCODINGS.val
    rw [lc]; simpa [COMMON_ENCODINGS] using few
  have checked := Straight.holds _ bound
  by_cases s4 : Std.U32.max < n.val
  · have e := err4 s4
    subst e
    refine ⟨.Err write.TOO_LARGE,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass counts _).trans
      ((Straight.pass run3 _).trans ?_))),.inr ⟨by omega,rfl⟩⟩
    dsimp only
    simp only [lift,step_eq,bind_ok,checked,laid,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      summed,run4]
  obtain ⟨t,e,_⟩ := ok4 (by omega)
  subst e
  have fits : (made es.val common.val ps.val personalities.val finish).length < 2^32 := by omega
  have low (x : Std.U64) (h : x.val < 2^32) : (UScalar.cast .U32 x).val = x.val := by simp; omega
  obtain ⟨nx,more,wmore,isnx⟩ := Straight.plus32 nc 1#u32 (by rw [isnc]; change ps.val.length + 1 ≤ _; omega)
  have isnx : nx.val = ps.val.length + 1 := by rw [isnx,isnc]; rfl
  have iscp := low l.personalities (by omega)
  have isci := low l.index (by omega)
  have iscl := low l.lsdas (by omega)
  have iscb := low l.pages (by omega)
  have size : (bytes (lsdaFields (es.val.map entry))).length = 8 * es.val.countP (·.lsda_off.isSome) := lsdas_length _
  have all := (w32 1#u32).seq ((w32 28#u32).seq ((w32 (UScalar.cast .U32 (Slice.len common))).seq
    ((w32 (UScalar.cast .U32 l.personalities)).seq ((w32 pc).seq ((w32 (UScalar.cast .U32 l.index)).seq ((w32 nx).seq
    ((words common).seq ((words personalities).seq
    ((index es ps (UScalar.cast .U32 l.pages) (UScalar.cast .U32 l.lsdas) finish good (by omega) (by omega)).seq
    ((lsda_list es).seq (page_bodies es ps good)))))))))))
  have same : bytes [(4,(1#u32 : Std.U32).val)] ++ (bytes [(4,(28#u32 : Std.U32).val)] ++
      (bytes [(4,(UScalar.cast .U32 (Slice.len common)).val)] ++ (bytes [(4,(UScalar.cast .U32 l.personalities).val)] ++
      (bytes [(4,pc.val)] ++ (bytes [(4,(UScalar.cast .U32 l.index).val)] ++ (bytes [(4,nx.val)] ++
      (bytes (common.val.map fun v => (4,v.val)) ++ (bytes (personalities.val.map fun v => (4,v.val)) ++
      (bytes (heads finish.val (UScalar.cast .U32 l.pages).val (UScalar.cast .U32 l.lsdas).val (cut es.val ps.val)) ++
      (bytes (lsdaFields (es.val.map entry)) ++ (cut es.val ps.val).flatMap fun g => bytes g.fields)))))))))) =
      made es.val common.val ps.val personalities.val finish := by
    rw [made,table,rows,size,isc',iscp,isci,iscl,iscb,ispers,isindex,islsdas,ispages,ispc,isnx]
    simp only [List.map_map,List.length_map,cut_length,Function.comp_def]
    simp [bytes]
  rw [same] at all
  obtain ⟨out,run,is⟩ := all (alloc.vec.Vec.with_capacity Std.U8 (UScalar.cast .Usize t)) (by
    change 0 + _ < _; omega)
  refine ⟨.Ok out,(Straight.pass run1 _).trans ((Straight.pass run2 _).trans ((Straight.pass counts _).trans
    ((Straight.pass run3 _).trans ?_))),.inl ⟨fits,out,rfl,is⟩⟩
  dsimp only
  simp only [lift,step_eq,bind_ok,checked,laid,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    summed,run4,more,wmore]
  have run := congrArg (fun r => Std.bind r fun out => ok (core.result.Result.Ok (E := Str) out)) run
  simp only [step_eq,bind_ok,Std.bind_assoc] at run
  exact run

#print axioms table_written

end UnwindTable
