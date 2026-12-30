import FramePlans
import FrameStored
import FrameTable
import FrameWrittenRun

/-! What `write_eh_frame` leaves in the file for links of every kind: each record has the bytes that its own theorem says, the rest of the section is zero, and
the search table lists the records by address. [FrameStored](FrameStored.lean) says this for programs at a fixed address, in the words of the claim about them. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FrameSections (Image bytes place Space)
open FrameStored (IsFile Same Sorts)
open FrameThreads (Free)
open FrameWriteRun (collects spans)
open FrameWrittenRun (Shows)
namespace FrameBody
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

abbrev Frag := _root_.bald_output_eh_record.bald_layout_script_types.Frag
abbrev Rows := List (Std.U64 × Std.U64)

/-- The rows as numbers. -/
def numbers (rows : Rows) : List SystemLink.Unwind.Row := rows.map fun r => (r.1.val,r.2.val)

/-- The distance fits if the writer accepted it. -/
theorem reaches {x base : Std.U64} (h : FrameHeader.Near x base) (low : x.val < 2^63 ∧ base.val < 2^63) : SystemLink.Unwind.Reaches x.val base.val := by
  obtain ⟨v,ok_⟩ := FrameHeaderReach.near_fits h low
  unfold LinkReference.Frames.relative at ok_
  cases fits : (decide (-2147483648 ≤ (x.val : Int)-base.val) && decide ((x.val : Int)-base.val < 2147483648)) with
  | false => simp only [fits,Relr.Elf.need] at ok_; cases ok_
  | true =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    exact fits

/-- The link as the writer gets it, whatever its kind, for a file with any contents. -/
structure Fits (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  room : Space out layout osec hdr
  /-- The link is not an incremental one. -/
  alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false
  same : Same par { files, layout, osec, recording := false } c
  sorts : Sorts (σ := σ) par
  linked : FrameRender.Linked τ
  shared : FrameThreads.Shared τ
  plain : c.recording = false ∧ c.layout.arch = .X86_64
  whole : FrameThreads.Whole c.layout.eh
  apart : place osec+osec.size.val ≤ place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ place osec

/-- The same with a section that is still blank. -/
structure Given (par : bald_par.Par) (cache : bald_input_cache_state.CacheRecorder (σ := σ)) (out : Image) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  room : Space out layout osec hdr
  /-- The link is not an incremental one. -/
  alone : ∃ r, bald_input_cache_state.CacheRecorder.read cache = ok r ∧ bald_input_cache_state.incremental_enabled r = ok false
  same : Same par { files, layout, osec, recording := false } c
  sorts : Sorts (σ := σ) par
  linked : FrameRender.Linked τ
  shared : FrameThreads.Shared τ
  plain : c.recording = false ∧ c.layout.arch = .X86_64
  whole : FrameThreads.Whole c.layout.eh
  apart : place osec+osec.size.val ≤ place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ place osec
  zero : ∀ i < layout.eh.size.val, (bytes out)[place osec+layout.eh.base.val+i]? = some 0#u8

theorem Given.fits {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {out : Image} {files : Slice (bald_input_types.ObjectFile (σ := σ))}
    {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (h : Given par cache out files layout osec hdr c) : Fits par cache out files layout osec hdr c :=
  ⟨h.room,h.alone,h.same,h.sorts,h.linked,h.shared,h.plain,h.whole,h.apart⟩


/-- What Bald's own records for the PLT are to be, as fragments behind those of the inputs. A link without a PLT has none. -/
structure Own (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ)) (frags own : List Frag)
    (S : Frag → List Std.U8 → Prop) (new : Frag → Rows) : Prop where
  behind : ∀ f ∈ frags, ∀ g ∈ own, f.out_off.val+f.len.val ≤ g.out_off.val
  inside : ∀ g ∈ own, g.out_off.val+g.len.val ≤ layout.eh.size.val
  stores : ∀ {ps b b' rows}, FramePlans.Chain layout.eh.generated ps → FramePlans.Wrote layout.eh osec layout.outsecs ps b b' rows →
    place osec+layout.eh.base.val+layout.eh.size.val ≤ b.length → b'.length = b.length ∧ rows.Perm (own.flatMap new) ∧
      (∀ g ∈ own, S g ((b'.drop (place osec+layout.eh.base.val+g.out_off.val)).take g.len.val)) ∧
      ∀ i, (∀ g ∈ own, ¬(place osec+layout.eh.base.val+g.out_off.val ≤ i ∧ i < place osec+layout.eh.base.val+g.out_off.val+g.len.val)) → b'[i]? = b[i]?

theorem own_none {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)} (alone : layout.eh.generated = none) (osec : bald_layout_merge_types.OutputSection (σ := σ))
    (frags : List Frag) (S : Frag → List Std.U8 → Prop) (new : Frag → Rows) : Own layout osec frags [] S new where
  behind := by simp
  inside := by simp
  stores := by
    intro ps b b' rows chain wrote _
    rw [alone] at chain
    cases chain
    obtain ⟨rfl,rfl⟩ := wrote
    simp

theorem stored_self (l : List Std.U8) (a n : Nat) (fits : a+n ≤ l.length) : l.setSlice! a ((l.drop a).take n) = l := by
  refine List.ext_getElem? fun i => ?_
  rw [FrameSections.stored_at _ _ _ _ (by rw [List.length_take,List.length_drop]; omega)]
  split
  · rename_i h
    rw [List.length_take,List.length_drop] at h
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
    congr 1; omega
  · rfl

/-- What each record is to be, and its rows in the table. -/
structure Asked (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (c : _root_.bald_output_eh_record.FragContext (σ := τ))
    (own : List Frag) (S : Frag → List Std.U8 → Prop) (new : Frag → Rows) (wrong : Frag → Prop) : Prop where
  shows_ : ∀ (part : Slice Frag) (i : Nat) f, part.val[i]? = some f → f ∈ c.layout.eh.frags.val → Shows c part (collects c) i f.len.val (S f) (new f) (wrong f)
  fits : FrameRuns.Fits layout.eh.size.val 0 (spans c.layout.eh.frags.deref)
  distinct : (((c.layout.eh.frags.val ++ own).flatMap new).map (·.1.val)).Nodup
  count : ((c.layout.eh.frags.val ++ own).flatMap new).length = layout.eh.fde_count.val
  short : layout.eh.fde_count.val < 2^32

theorem inside_of {size : Nat} {frags : List Frag} (fits : FrameRuns.Fits size 0 (frags.map fun f => (f.out_off,core.convert.num.FromU64U32.from f.len))) {f : Frag} (m : f ∈ frags) :
    f.out_off.val+f.len.val ≤ size := by
  have go : ∀ {frags : List Frag} {at_ : Nat}, FrameRuns.Fits size at_ (frags.map fun f => (f.out_off,core.convert.num.FromU64U32.from f.len)) → ∀ f ∈ frags, f.out_off.val+f.len.val ≤ size := by
    intro frags
    induction frags with
    | nil => simp
    | cons g gs ih =>
      intro at_ fits f m
      simp only [List.map_cons,FrameRuns.Fits] at fits
      rcases List.mem_cons.mp m with rfl | m
      · have := fits.2.2.bound; simpa using this
      · exact ih fits.2.2 f m
  exact go fits f m

/-- The file `b` has the bytes of `image` in the section and in its search table. Other writers can change the rest. -/
def Has (b : ByteArray) (image : List Std.U8) (at_ size hdr rows : Nat) : Prop :=
  ∀ k x, (at_ ≤ k ∧ k < at_+size) ∨ (hdr ≤ k ∧ k < hdr+(12+8*rows)) → image[k]? = some x → Relr.Elf.bytes b k = x.val

theorem has {b : ByteArray} {image : List Std.U8} (file : IsFile b image) (at_ size hdr rows : Nat) : Has b image at_ size hdr rows := fun k x _ => file k x

/-- **The section and its table after `write_eh_frame`.** The bytes of the file outside both stay. -/
theorem body_written {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (given : Given par cache out files layout osec hdr c) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {wrong : Frag → Prop} {own : List Frag}
    (asked : Asked layout c own S new wrong) (owned : Own layout osec c.layout.eh.frags.val own S new)
    (low : osec.addr.val+layout.eh.base.val < 2^63 ∧ hdr.addr.val+4 < 2^63 ∧ ∀ r ∈ (c.layout.eh.frags.val ++ own).flatMap new, r.1.val < 2^63 ∧ r.2.val < 2^63)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) :
    ∃ (body : List Std.U8) (table : Rows), body.length = layout.eh.size.val ∧ (∀ i x, body[i]? = some x → (bytes image)[place osec+layout.eh.base.val+i]? = some x) ∧
      (∀ f ∈ c.layout.eh.frags.val ++ own, S f ((body.drop f.out_off.val).take f.len.val)) ∧ (∀ k < layout.eh.size.val, Free (c.layout.eh.frags.val ++ own) k → body[k]? = some 0#u8) ∧
      table.Perm ((c.layout.eh.frags.val ++ own).flatMap new) ∧ table.Pairwise (fun a b => a.1.val < b.1.val) ∧
      (∀ b, Has b (bytes image) (place osec+layout.eh.base.val) layout.eh.size.val (place hdr) layout.eh.fde_count.val → SystemLink.Unwind.Tabled b (place hdr) hdr.addr.val (osec.addr.val+layout.eh.base.val) (numbers table)) ∧
      (bytes image).length = (bytes out).length ∧
      ∀ i, (i < place osec+layout.eh.base.val ∨ place osec+layout.eh.base.val+layout.eh.size.val ≤ i) → (i < place hdr ∨ place hdr+(12+8*layout.eh.fde_count.val) ≤ i) →
        (bytes image)[i]? = (bytes out)[i]? := by
  obtain ⟨room,alone,same,sorts,linked,shared,⟨quiet,arch⟩,whole,apart,zero⟩ := given
  obtain ⟨shows_,fits,distinct,count,short⟩ := asked
  have keeps : ∀ {a b : Image} {r s}, bald_plt_unwind.write a layout.eh osec layout.outsecs r = ok (.Ok (),b,s) → (bytes b).length = (bytes a).length := by
    intro a b r s h
    obtain ⟨ps,new,_,_,wrote⟩ := FramePlans.plans h
    exact FramePlans.wrote_length wrote
  obtain ⟨old,body,first,mid2,rows0,rows,table,slots,old',index,frames,n,len,had,wrote,start,plans,order,frames_,n_,len',_,head,puts⟩ := FrameSections.around room alone keeps ran
  obtain ⟨slots',wrote⟩ := same.records.mp ⟨slots,wrote⟩
  have size : c.layout.eh.size.val = old.val.length := by rw [same.size]; exact len.symm
  obtain ⟨r,body',run,bl,_,good⟩ := FrameThreads.records_exact linked shared par quiet arch whole rfl shows_ true preserve old size (by rw [len]; exact fits)
  have := wrote.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨rowsAre0,records,others⟩ := good _ _ rfl
  replace rowsAre0 := rowsAre0 rfl
  have hfile := room.file.2
  have ffile := room.file.1
  have inside := room.inside
  have firstLen : (bytes first).length = (bytes out).length := by rw [start]; simp
  obtain ⟨ps,more,chain,rowsMore,wrote⟩ := FramePlans.plans plans
  obtain ⟨midLen,moreAre,ownAre,elsewhere⟩ := owned.stores chain wrote (by rw [firstLen]; omega)
  have rowsAre : rows.val.Perm ((c.layout.eh.frags.val ++ own).flatMap new) := by rw [rowsMore,rowsAre0,List.flatMap_append]; exact moreAre.append_left _
  -- The table.
  obtain ⟨mid,sorted_,rest⟩ := order
  obtain ⟨mid',sorted',perm,by_⟩ := sorts.sort rows (by rw [rowsAre.length_eq]; omega)
  obtain rfl : mid = mid' := by simpa using sorted_.symm.trans sorted'
  replace perm := perm.trans rowsAre
  have nodup : (mid.val.map (·.1.val)).Nodup := ((perm.map _).nodup_iff).mpr distinct
  have one : table = mid := by
    split at rest
    · simpa using rest.symm.trans (FrameStored.keeps mid nodup)
    · exact rest.symm
  subst one
  have many : table.val.length = layout.eh.fde_count.val := by rw [perm.length_eq,count]
  have strict : table.val.Pairwise fun a b => a.1.val < b.1.val := by
    have apart_ := List.pairwise_map.mp nodup
    exact (by_.and apart_).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  have table_ : table.deref.val = table.val := alloc.vec.Vec.from_val _ _
  have head := same.header.mp head
  obtain ⟨back,near⟩ := FrameHeaderReach.reached (by rw [table_]; exact len') head
  have after : (core.num.U64.wrapping_add hdr.addr 4#u64).val = hdr.addr.val+4 := by
    rw [core.num.U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have rowLow : ∀ t ∈ table.val, t.1.val < 2^63 ∧ t.2.val < 2^63 := fun t m => low.2.2 t (perm.mem_iff.mp m)
  obtain ⟨r,run',full,tabled⟩ := FrameTable.tabled par old' hdr.addr frames table.deref n (by rw [table_]; exact len') (by rw [table_]; exact n_) (by omega)
    (by have := reaches back ⟨by omega,by omega⟩; rwa [after] at this) (fun t m => by
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
      rw [table_] at mt
      obtain ⟨a,b⟩ := near t (by rw [table_]; exact mt)
      have := rowLow t mt
      exact ⟨reaches a ⟨this.1,by omega⟩,reaches b ⟨this.2,by omega⟩⟩)
  obtain rfl : index = r := by simpa using head.symm.trans run'
  rw [table_] at full
  have puts := puts (full.trans len'.symm)
  -- The section with all records.
  let a := place osec+layout.eh.base.val
  let whole_ := ((bytes mid2).drop a).take layout.eh.size.val
  have wholeLen : whole_.length = layout.eh.size.val := by simp only [whole_,a,List.length_take,List.length_drop]; omega
  have wholeAt (k : Nat) (lt : k < layout.eh.size.val) : whole_[k]? = (bytes mid2)[a+k]? := by
    simp only [whole_]; rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
  have firstAt (k : Nat) (lt : k < layout.eh.size.val) : (bytes first)[a+k]? = body.val[k]? := by
    rw [start,FrameSections.stored_at _ _ _ _ (by omega),ite_eq_left (by omega)]
    congr 1; omega
  have cut (o n : Nat) (le : o+n ≤ layout.eh.size.val) : (whole_.drop o).take n = ((bytes mid2).drop (a+o)).take n := by
    simp only [whole_]
    rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]
  have fragIn : ∀ f ∈ c.layout.eh.frags.val, f.out_off.val+f.len.val ≤ layout.eh.size.val := fun f m => inside_of (by have := fits; unfold FrameWriteRun.spans alloc.vec.Vec.deref at this; rwa [Slice.from_val] at this) m
  rw [← stored_self (bytes mid2) a layout.eh.size.val (by omega)] at puts
  obtain ⟨sameSize,inBody,inIndex,_,outside⟩ := FrameSections.holds (l := bytes mid2) (body := whole_) (index := index.val) (a := place osec+layout.eh.base.val) (h := place hdr)
    (n := 12+8*table.val.length) (tail := 8*(layout.eh.fde_count.val-table.val.length)) (by omega) (by omega) full (by omega)
  rw [← puts] at sameSize inBody inIndex outside
  refine ⟨whole_,table.val,wholeLen,inBody,fun f m => ?_,fun k lt free => ?_,perm,strict,fun b file => ?_,by omega,fun i x y => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · have ins := fragIn f m
      have same_ : (whole_.drop f.out_off.val).take f.len.val = (body.val.drop f.out_off.val).take f.len.val := by
        refine List.ext_getElem? fun k => ?_
        by_cases lt : k < f.len.val
        · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop,wholeAt _ (by omega),
            elsewhere _ (fun g mg => by have := owned.behind f m g mg; simp only [a]; omega),firstAt _ (by omega)]
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_eq_none (by rw [List.length_take]; omega)]
      rw [same_]; exact records f m
    · rw [cut _ _ (owned.inside f m)]; exact ownAre f m
  · have off : (bytes mid2)[a+k]? = (bytes first)[a+k]? := elsewhere _ fun g mg => by
      have := free g (List.mem_append_right _ mg); simp only [a]; omega
    rw [wholeAt k lt,off,firstAt k lt]
    rcases others k (by omega) (fun f m => free f (List.mem_append_left _ m)) with h | h
    · rw [h,had k lt]; exact zero k lt
    · exact h
  · have := tabled b (place hdr) fun i x h => file _ _ (.inr (by have := (List.getElem?_eq_some_iff.mp h).1; omega)) (inIndex i x h)
    rw [frames_] at this
    have same_ : FrameTable.rows table.deref = numbers table.val := by unfold FrameTable.rows numbers; rw [table_]
    rwa [same_] at this
  · rw [outside i (by omega) (by omega),elsewhere i (fun g mg => by have := owned.inside g mg; omega),start,FrameSections.stored_at _ _ _ _ (by omega),
      ite_eq_right (by omega)]

/-- **What the file has after the writer**, for the claim: the bytes of the section, whatever its records are to be, and its search table at `at_` if the link has one. -/
def Left (cs : SystemLink.Meaning.Case) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec : bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) (hdr at_ : Nat) : Prop :=
  ∀ {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {wrong : Frag → Prop} {own : List Frag}, Asked layout c own S new wrong → Own layout osec c.layout.eh.frags.val own S new →
    osec.addr.val+layout.eh.base.val < 2^63 → (∀ r ∈ (c.layout.eh.frags.val ++ own).flatMap new, r.1.val < 2^63 ∧ r.2.val < 2^63) →
    ∃ body : List Std.U8, body.length = layout.eh.size.val ∧ (∀ i x, body[i]? = some x → Relr.Elf.bytes cs.bytes (place osec+layout.eh.base.val+i) = x.val) ∧
      (∀ f ∈ c.layout.eh.frags.val ++ own, S f ((body.drop f.out_off.val).take f.len.val)) ∧ (∀ k < layout.eh.size.val, Free (c.layout.eh.frags.val ++ own) k → body[k]? = some 0#u8) ∧
      (cs.options.frameHeader = true → ∃ table : Rows, table.Perm ((c.layout.eh.frags.val ++ own).flatMap new) ∧ table.Pairwise (fun a b => a.1.val < b.1.val) ∧
        SystemLink.Unwind.Tabled cs.bytes at_ hdr (osec.addr.val+layout.eh.base.val) (numbers table))

/-- `write_eh_frame` leaves this with a search table. -/
theorem left {par : bald_par.Par} {cache : bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : Image}
    {files : Slice (bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (given : Given par cache out files layout osec hdr c) (low : hdr.addr.val+4 < 2^63) (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image))
    {cs : SystemLink.Meaning.Case} (file : Has cs.bytes (bytes image) (place osec+layout.eh.base.val) layout.eh.size.val (place hdr) layout.eh.fde_count.val) :
    Left cs layout osec c hdr.addr.val (place hdr) := by
  intro S new wrong own asked owned base rows
  obtain ⟨body,table,size,holds,each,zeros,perm,strict,tabled,_,_⟩ := body_written given asked owned ⟨base,low,rows⟩ ran
  refine ⟨body,size,fun i x h => file _ _ (.inl ?_) (holds i x h),each,zeros,fun _ => ⟨table,perm,strict,tabled _ file⟩⟩
  have := (List.getElem?_eq_some_iff.mp h).1
  omega

#print axioms left
#print axioms body_written
end FrameBody
