import DsoReturns
import DsoIntact
import DsoVersym
import DsoVerdef
import LibraryStage

set_option linter.unusedSimpArgs false

/-! Bald accepts the version tables of a library that are as the ELF specification says. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open LinkFields (number_unsigned)
open Relr.Elf (number)
open LinkBytes (bytes)
open bald_elf_abi (Shdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The search for the first section of a kind. -/
theorem kind_finds (hs : Slice Shdr) {F : Type} {inst : core.ops.function.FnMut F Shdr Bool} {f : F} {kind : Std.U32}
    (test : ∀ a, inst.call_mut f a = ok (decide (a.sh_type = kind),f)) : ∃ i it, core.slice.Slice.iter hs = ok i ∧
      core.slice.iter.IteratorSliceIter.find inst i f = ok (hs.val.find? (·.sh_type = kind),it) := by
  obtain ⟨j,run⟩ := IteratorStream.find (core.iter.traits.iterator.IteratorSliceIter Shdr) inst f _ test (IteratorStream.slice hs)
  exact ⟨_,j,rfl,by unfold core.slice.iter.IteratorSliceIter.find; simpa using run⟩

theorem multiple (x n : Std.U64) (even : x.val % n.val = 0) : core.num.U64.is_multiple_of x n = ok true := by
  simp [core.num.U64.is_multiple_of,UScalar.is_multiple_of,even]

theorem quotient (x n : Std.U64) (some_ : 0 < n.val) : ∃ z, x / n = ok z ∧ z.val = x.val / n.val :=
  UScalar.div_spec x (y := n) (by omega)

/-- The table with the version index of each symbol, if there is one. -/
theorem versym_accepts (host : Host σ) (half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = unsigned l) {nm : Str} {d : Slice Std.U8}
    (at_ : CastsAt σ U16.Insts.BytemuckPodPod 2 2 d.val) {hs : Slice Shdr}
    (whole : ∀ x ∈ hs.val, x.sh_type.val = 0x6fffffff → x.sh_entsize.val = 2 ∧ x.sh_size.val % 2 = 0 ∧ x.sh_offset.val % 2 = 0 ∧
      x.sh_offset.val + x.sh_size.val ≤ d.val.length) : Accepts (parse_versym (σ := σ) nm d hs) fun _ => True := by
  obtain ⟨i,it,iter,found⟩ := kind_finds hs (kind := bald_elf_types.SHT_GNU_VERSYM)
    (inst := parse_versym.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1ShdrBool) (f := ()) (fun a => rfl)
  unfold parse_versym
  simp only [iter,Std.bind_ok,found]
  cases is : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERSYM) with
  | none => exact .value trivial
  | some x =>
    have kind : x.sh_type.val = 0x6fffffff := by
      have := List.find?_some is
      rw [of_decide_eq_true this]; simp [bald_elf_types.SHT_GNU_VERSYM]
    obtain ⟨stride,even,aligned,fits⟩ := whole x (List.mem_of_find?_eq_some is) kind
    have two : (UScalar.cast .U64 2#usize : Std.U64).val = 2 := by rw [widened64]; rfl
    have stride : x.sh_entsize = UScalar.cast .U64 2#usize := UScalar.eq_of_val_eq (by rw [stride,two])
    obtain ⟨q,quot,q_⟩ := quotient x.sh_size (UScalar.cast .U64 2#usize) (by omega)
    obtain ⟨n,wide,n_⟩ := host.whole q
    obtain ⟨t,rows,_⟩ := casts host half at_ (off := x.sh_offset) (count := n) (what := toStr "versym") aligned (by rw [n_,q_,two]; omega)
    refine ⟨some t,?_,trivial⟩
    simp only [uncurry,lift,Std.bind_ok,stride,bne_self_eq_false,Bool.false_eq_true,ite_false,multiple x.sh_size 2#u64 even,ite_true,quot,wide,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,rows,core.result.Result.Insts.AnyhowContext.with_context]

/-- The definition of a version at `p` is complete. -/
structure Complete (b : ByteArray) (stop names p : Nat) : Prop where
  room : p+20 ≤ stop
  form : number b p 2 = 1
  used : number b (p+6) 2 ≠ 0
  past : 20 ≤ number b (p+12) 4
  even : number b (p+12) 4 % 4 = 0
  inside : p + number b (p+12) 4 + 8 ≤ stop
  label : number b (p + number b (p+12) 4) 4 < names
  leads : number b (p+16) 4 = 0 ∨ p + number b (p+16) 4 + 20 ≤ stop

/-- What reading a definition also needs of the calls outside of the translation. -/
structure DefinedAt (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop where
  verdef : CastsAt σ bald_elf_abi.Verdef.Insts.BytemuckPodPod 20 4 d
  verdaux : CastsAt σ bald_elf_abi.Verdaux.Insts.BytemuckPodPod 8 4 d
  scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n

theorem verdef_at_accepts (host : Host σ) (layouts : DefinedLayouts σ) {d : Slice Std.U8} (at_ : DefinedAt σ d.val) {nm : Str} {strings : Slice Std.U8}
    {p stop : Std.Usize} (fits : stop.val ≤ d.val.length) (even : p.val % 4 = 0) (whole : Complete (bytes d.val) stop.val strings.val.length p.val) :
    Accepts (verdef_at (σ := σ) nm d strings (p,stop)) fun _ => True := by
  have most := d.property
  have room := whole.room
  have p_ : (UScalar.cast .U64 p : Std.U64).val = p.val := widened64 _
  obtain ⟨t,first,vd,read,vd_⟩ := records host layouts.verdef at_.verdef (off := UScalar.cast .U64 p) (what := toStr "verdef") (by rw [p_]; exact even)
    (by omega) (by decide)
  rw [p_] at vd_
  have cell' (k n : Nat) (h : k+n ≤ 20) := cell (l := d.val) (p := p.val) (N := 20) (k := k) (n := n) (by omega) h
  have form : vd.vd_version = 1#u16 := UScalar.eq_of_val_eq (by rw [vd_.form,cell' _ _ (by omega)]; exact whole.form)
  have used : ¬ vd.vd_cnt = 0#u16 := fun h => whole.used (by rw [← cell' _ _ (by omega),← vd_.count,h]; rfl)
  have aux_ : vd.vd_aux.val = number (bytes d.val) (p.val+12) 4 := by rw [vd_.aux,cell' _ _ (by omega)]
  have next_ : vd.vd_next.val = number (bytes d.val) (p.val+16) 4 := by rw [vd_.next,cell' _ _ (by omega)]
  obtain ⟨size,size_run⟩ := at_.verdef.size
  have size_ := layouts.verdef.size _ size_run
  obtain ⟨size',size_run'⟩ := at_.verdaux.size
  have size_' := layouts.verdaux.size _ size_run'
  have small : (UScalar.cast .U32 size : Std.U32).val = 20 := by rw [UScalar.cast_val_eq,size_]; rfl
  have least : ¬ vd.vd_aux < UScalar.cast .U32 size := by
    intro h; have h : vd.vd_aux.val < (UScalar.cast .U32 size : Std.U32).val := h
    have := whole.past; omega
  have inside := whole.inside
  have aux' := widened vd.vd_aux
  obtain ⟨q,plus_,q_⟩ := adds (x := p) (y := UScalar.cast .Usize vd.vd_aux) (by omega)
  obtain ⟨q',plus_',q_'⟩ := adds (x := q) (y := size') (by omega)
  have q64 : (UScalar.cast .U64 q : Std.U64).val = q.val := widened64 _
  have even' := whole.even
  obtain ⟨t',second,aux,read',aux'_⟩ := records host layouts.verdaux at_.verdaux (off := UScalar.cast .U64 q) (what := toStr "verdaux")
    (by rw [q64]; omega) (by omega) (by decide)
  have label : (UScalar.cast .U64 aux.vda_name : Std.U64).val < strings.val.length := by
    have : (UScalar.cast .U64 aux.vda_name : Std.U64).val = aux.vda_name.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [this,aux'_.label,q64,cell (by omega) (by omega),show q.val + 0 = p.val + number (bytes d.val) (p.val+12) 4 by omega]
    exact whole.label
  obtain ⟨text,named⟩ := spells host at_.scans label
  have near : verdef_at.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once stop q' = ok false := by
    show ok (decide (q' > stop)) = ok false
    rw [decide_eq_false]; intro h; have h : stop.val < q'.val := h
    omega
  unfold verdef_at
  simp only [uncurry,lift,Std.bind_ok,first,core.result.Result.Insts.CoreOpsTry.branch,read,form,bne_self_eq_false,Bool.false_eq_true,ite_false,used,size_run,least,
    plus_,core.option.Option.ok_or_else,size_run',plus_',core.option.Option.is_none_or,near,second,read',named]
  by_cases last : vd.vd_next = 0#u32
  · rw [ite_eq_left last]; exact .value trivial
  rw [ite_eq_right last]
  have leads : p.val + vd.vd_next.val + 20 ≤ stop.val := by
    rcases whole.leads with none_ | some_
    · exact absurd (UScalar.eq_of_val_eq (by rw [next_,none_]; rfl)) last
    · omega
  have next' := widened vd.vd_next
  obtain ⟨r,plus2,r_⟩ := adds (x := p) (y := UScalar.cast .Usize vd.vd_next) (by omega)
  obtain ⟨r',plus3,r_'⟩ := adds (x := r) (y := size) (by omega)
  have near : verdef_at.closure_4.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once stop r' = ok false := by
    show ok (decide (r' > stop)) = ok false
    rw [decide_eq_false]; intro h; have h : stop.val < r'.val := h
    omega
  simp only [plus2,plus3,near,Bool.false_eq_true,ite_false,Std.bind_ok]
  exact .value trivial

/-- Storing the value of a version succeeds. -/
theorem puts {T : Type} (copy : core.marker.Copy T) (l : alloc.vec.Vec (Option T)) (k : Std.U16) (x : T) : ∃ m, put_version copy l k x = ok m := by
  have wide : (core.convert.num.FromUsizeU16.from k).val = k.val := by simp
  have store (w : alloc.vec.Vec (Option T)) (lt : k.val < w.val.length) : ∃ m, (do
      let (_,back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) w (core.convert.num.FromUsizeU16.from k)
      ok (back (some x))) = ok m := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize
    obtain ⟨y,read,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec w (core.convert.num.FromUsizeU16.from k) (by rw [wide]; exact lt))
    exact ⟨w.set (core.convert.num.FromUsizeU16.from k) (some x),by simp only [read,Std.bind_ok,bind_tc_ok,uncurry]⟩
  unfold put_version
  simp only [lift,Std.bind_ok]
  by_cases past : core.convert.num.FromUsizeU16.from k ≥ alloc.vec.Vec.len l
  · rw [ite_eq_left past]
    have top : k.val + 1 ≤ Std.Usize.max := by have := k.hBounds; scalar_tac
    obtain ⟨n,add1,add2,n_⟩ := Straight.plusSize (core.convert.num.FromUsizeU16.from k) 1#usize (by rw [wide]; exact top)
    obtain ⟨w,grown,w_⟩ := Straight.result (alloc.vec.Vec.resize_spec (core.clone.CloneOption copy.cloneInst) l n none (by rfl))
    obtain ⟨m,stored⟩ := store w (by rw [w_]; simp [n_])
    refine ⟨m,?_⟩
    simp only [add1,add2,lift,Std.bind_ok,grown]
    exact stored
  · rw [ite_eq_right past]
    have lt : k.val < l.val.length := by
      have : ¬ (alloc.vec.Vec.len l).val ≤ (core.convert.num.FromUsizeU16.from k).val := past
      rw [wide] at this; simpa using this
    simpa only [Std.bind_ok] using store l lt

open SystemLink.Stages (chained) in
theorem chained_whole {b : ByteArray} {stop names : Nat} : ∀ {count p}, chained b stop names count p = true → Complete b stop names p ∧
    (number b (p+16) 4 ≠ 0 → (p + number b (p+16) 4) % 4 = 0 ∧ ∃ rest, chained b stop names rest (p + number b (p+16) 4) = true)
  | 0, _, h => by simp [chained] at h
  | count+1, p, h => by
    unfold chained at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨room,form⟩,_⟩,used⟩,past⟩,inside⟩,even⟩,label⟩,leads⟩ := h
    split at leads
    · rename_i last
      have last : number b (p+16) 4 = 0 := by simpa using leads
      exact ⟨⟨room,form,used,past,even,inside,label,.inl last⟩,fun h => absurd last h⟩
    · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at leads
      obtain ⟨⟨_,even'⟩,rest⟩ := leads
      exact ⟨⟨room,form,used,past,even,inside,label,.inr (chained_whole rest).1.room⟩,fun _ => ⟨even',_,rest⟩⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open SystemLink.Stages (chained) in
/-- The loop over the definitions reads all of them. -/
theorem verdef_loop_accepts (host : Host σ) (layouts : DefinedLayouts σ) {d : Slice Std.U8} (at_ : DefinedAt σ d.val) {nm : Str} {strings : Slice Std.U8}
    {size base stop : Std.Usize} (size_ : size.val = 20) (fits : stop.val ≤ d.val.length) {count : Nat} (even : base.val % 4 = 0)
    (whole : chained (bytes d.val) stop.val strings.val.length count base.val = true) (names) :
    Accepts (parse_verdef_loop (σ := σ) size nm d names strings stop base) fun _ => True := by
  have most := d.property
  have gives := loop_gives (body := fun (x : alloc.vec.Vec (Option (Slice Std.U8)) × Std.Usize) => parse_verdef_loop.body (σ := σ) size nm d strings stop x.1 x.2)
    (fun x => x.2.val % 4 = 0 ∧ ∃ count, chained (bytes d.val) stop.val strings.val.length count x.2.val = true) (fun x => stop.val - x.2.val)
    (fun r => ∃ v, r = .Ok v) (by
      rintro ⟨names,pos⟩ ⟨even,count,whole⟩
      dsimp only at even whole ⊢
      obtain ⟨here,next⟩ := chained_whole whole
      have room := here.room
      obtain ⟨n,add1,add2,n_⟩ := Straight.plusSize pos size (by omega)
      have inside : n ≤ stop := by show n.val ≤ stop.val; omega
      obtain ⟨⟨k,text,q⟩,run,_⟩ := verdef_at_accepts host layouts at_ (nm := nm) fits even here
      have defines := verdef_at_ok host layouts run
      obtain ⟨w,stored⟩ := puts (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) names k text
      unfold parse_verdef_loop.body
      simp only [add1,add2,lift,Std.bind_ok,inside,ite_true,run,core.result.Result.Insts.CoreOpsTry.branch,uncurry,stored]
      cases q with
      | none => exact .value ⟨_,rfl⟩
      | some q =>
        have leads := defines.leads
        simp only [Option.map_some] at leads
        split at leads
        · cases leads
        rename_i some_
        have q_ := Option.some.inj leads
        have room' := defines.room q.val (by simp)
        obtain ⟨even',rest⟩ := next some_
        refine .value ⟨⟨by dsimp only; omega,?_⟩,by dsimp only; omega⟩
        dsimp only; rw [q_]; exact rest)
    (names,base) ⟨even,count,whole⟩
  obtain ⟨r,run,v,rfl⟩ := gives
  exact ⟨v,run,trivial⟩

/-- This section is a string table in the file: empty, or with a zero byte at both ends. -/
structure Strings (d : List Std.U8) (t : Shdr) : Prop where
  kind : t.sh_type.val = 3
  fits : t.sh_offset.val + t.sh_size.val ≤ d.length
  ends : t.sh_size.val = 0 ∨ d[t.sh_offset.val]? = some 0#u8 ∧ d[t.sh_offset.val + t.sh_size.val - 1]? = some 0#u8

theorem Strings.bounded {d : List Std.U8} {t : Shdr} (h : Strings d t) {s : List Std.U8} (is : s = field d t.sh_offset.val t.sh_size.val) :
    s = [] ∨ s.head? = some 0#u8 ∧ s.getLast? = some 0#u8 := by
  have fits := h.fits
  have len : s.length = t.sh_size.val := by rw [is]; simp [field]; omega
  rcases h.ends with none_ | ⟨first,last⟩
  · exact .inl (List.length_eq_zero_iff.mp (len.trans none_))
  by_cases none_ : t.sh_size.val = 0
  · exact .inl (List.length_eq_zero_iff.mp (len.trans none_))
  refine .inr ⟨?_,?_⟩
  · rw [List.head?_eq_getElem?,is]
    unfold field
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]; exact first
  · rw [List.getLast?_eq_getElem?,len,is]
    unfold field
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,← last]; congr 1; omega

/-- The definitions of versions, if there are any. -/
theorem verdef_accepts (host : Host σ) (layouts : DefinedLayouts σ) {d : Slice Std.U8} (at_ : DefinedAt σ d.val) {nm : Str} {hs : Slice Shdr}
    (whole : ∀ x ∈ hs.val, x.sh_type.val = 0x6ffffffd → x.sh_offset.val % 4 = 0 ∧ x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧
      ∃ t, hs.val[x.sh_link.val]? = some t ∧ Strings d.val t ∧ ∃ count,
        SystemLink.Stages.chained (bytes d.val) (x.sh_offset.val + x.sh_size.val) t.sh_size.val count x.sh_offset.val = true) :
    Accepts (parse_verdef (σ := σ) nm d hs) fun _ => True := by
  have most := d.property
  obtain ⟨i,it,iter,found⟩ := kind_finds hs (kind := bald_elf_types.SHT_GNU_VERDEF)
    (inst := parse_verdef.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1ShdrBool) (f := ()) (fun a => rfl)
  unfold parse_verdef
  simp only [iter,Std.bind_ok,found,uncurry]
  cases is : hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERDEF) with
  | none => exact .value trivial
  | some x =>
    have kind : x.sh_type.val = 0x6ffffffd := by
      have := List.find?_some is
      rw [of_decide_eq_true this]; simp [bald_elf_types.SHT_GNU_VERDEF]
    obtain ⟨even,fits,t,link,strings,count,chain⟩ := whole x (List.mem_of_find?_eq_some is) kind
    have room := strings.fits
    have a_ := host.kept t.sh_offset
    have b_ := host.kept t.sh_size
    have c_ := host.kept x.sh_offset
    have e_ := host.kept x.sh_size
    obtain ⟨z,plus1,z_⟩ := adds (x := UScalar.cast .Usize t.sh_offset) (y := UScalar.cast .Usize t.sh_size) (by omega)
    obtain ⟨s,cut⟩ := gets (d := d) (a := UScalar.cast .Usize t.sh_offset) (z := z) (by omega) (by omega)
    have s_ := (piece_ok cut).2.2
    rw [show z.val - (UScalar.cast .Usize t.sh_offset : Std.Usize).val = t.sh_size.val by omega,a_] at s_
    obtain ⟨v,valid,_⟩ := bounds (nm := nm) (what := toStr "verdef string table") (strings.bounded s_)
    obtain ⟨y,plus2,y_⟩ := adds (x := UScalar.cast .Usize x.sh_offset) (y := UScalar.cast .Usize x.sh_size) (by omega)
    have link' : hs.val[(UScalar.cast .Usize x.sh_link : Std.Usize).val]? = some t := by rw [widened]; exact link
    have same_ : t.sh_type = bald_elf_types.SHT_STRTAB := UScalar.eq_of_val_eq (by rw [strings.kind,bald_elf_types.SHT_STRTAB]; rfl)
    have piece : parse_verdef.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared1SliceU8.call_once (d,UScalar.cast .Usize t.sh_offset) z =
      ok (some s) := cut
    have ends : parse_verdef.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once d y = ok true := by
      show ok (decide (y ≤ Slice.len d)) = ok true
      rw [decide_eq_true]; show y.val ≤ (Slice.len d).val; simp; omega
    obtain ⟨size,size_run⟩ := at_.verdef.size
    have size_ := layouts.verdef.size _ size_run
    have stop_ : y.val = x.sh_offset.val + x.sh_size.val := by omega
    have first := (chained_whole chain).1.room
    have least : ¬ x.sh_size < UScalar.cast .U64 size := by
      intro h; have h : x.sh_size.val < (UScalar.cast .U64 size : Std.U64).val := h
      rw [widened64] at h; omega
    have names : v.val.length = t.sh_size.val := by
      have len : s.val.length = t.sh_size.val := by rw [s_]; simp [field]; omega
      rcases validated valid with same | ⟨none_,_⟩
      · rw [same,len]
      · have := (chained_whole chain).1.label
        rw [none_] at len; simp at len; omega
    obtain ⟨w,run,_⟩ := verdef_loop_accepts host layouts at_ (nm := nm) (strings := v) (size := size) (base := UScalar.cast .Usize x.sh_offset) (stop := y)
      (count := count) size_ (by omega) (by omega) (by rw [names,stop_,c_]; exact chain) (alloc.vec.Vec.new (Option (Slice Std.U8)))
    refine ⟨w,?_,trivial⟩
    simp only [lift,Std.bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,link',core.option.Option.ok_or_else,
      core.result.Result.Insts.CoreOpsTry.branch,same_,bne_self_eq_false,Bool.false_eq_true,ite_false,plus1,core.option.Option.and_then,piece,valid,plus2,
      core.option.Option.filter,ends,ite_true,size_run,least,decide_false,Bool.and_false,run]

#print axioms verdef_accepts
#print axioms versym_accepts
#print axioms verdef_at_accepts
end bald_dynamic.bald_dso_tables
