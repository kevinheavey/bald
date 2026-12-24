import DsoStrings
import DsoVersions
import IteratorStream
import ParseLoops

/-! `.gnu.version_d`: the versions that a library defines. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ] [Calls σ]

structure VerdefOf (l : List Std.U8) (v : bald_elf_abi.Verdef) : Prop where
  form : v.vd_version.val = unsigned (field l 0 2)
  index : v.vd_ndx.val = unsigned (field l 4 2)
  count : v.vd_cnt.val = unsigned (field l 6 2)
  aux : v.vd_aux.val = unsigned (field l 12 4)
  next : v.vd_next.val = unsigned (field l 16 4)

structure VerdauxOf (l : List Std.U8) (v : bald_elf_abi.Verdaux) : Prop where
  label : v.vda_name.val = unsigned (field l 0 4)

/-- The records have the layout of the C structures that they mirror. -/
structure DefinedLayouts (σ : Type) [Foreign σ] [Calls σ] : Prop where
  verdef : Casts σ bald_elf_abi.Verdef.Insts.BytemuckPodPod 20 VerdefOf
  verdaux : Casts σ bald_elf_abi.Verdaux.Insts.BytemuckPodPod 8 VerdauxOf

/-- The record at `p` gives this index this name, and leads to the next one. Records end by `stop`. -/
structure Defines (b : ByteArray) (strings : List Std.U8) (stop p index : Nat) (text : List Std.U8) (next : Option Nat) : Prop where
  form : number b p 2 = 1
  fits : p + 20 ≤ b.size
  inside : p + number b (p+12) 4 + 8 ≤ stop
  numbered : index = number b (p+4) 2
  label : number b (p + number b (p+12) 4) 4 < strings.length
  named : text = spelled strings (number b (p + number b (p+12) 4) 4)
  leads : next = if number b (p+16) 4 = 0 then none else some (p + number b (p+16) 4)
  room : ∀ q ∈ next, q + 20 ≤ stop

/-- A field of a record is a number of the file. -/
theorem cell {l : List Std.U8} {p N k n : Nat} (fits : p+N ≤ l.length) (room : k+n ≤ N) :
    unsigned (field (field l p N) k n) = number (bytes l) (p+k) n := by
  rw [field_field _ _ _ _ _ room,LinkFields.number_unsigned _ _ _ (by omega)]

theorem beyond {F : Type} {inst : core.ops.function.FnOnce F Std.Usize Bool} {o : Option Std.Usize} {f : F}
    (h : core.option.Option.is_none_or inst o f = ok false) : ∃ x, o = some x ∧ inst.call_once f x = ok false := by
  cases o with
  | none => simp [core.option.Option.is_none_or] at h
  | some x => exact ⟨x,rfl,by simpa [core.option.Option.is_none_or] using h⟩

theorem verdef_at_ok (host : Host σ) (layouts : DefinedLayouts σ) {nm : Str} {d strings : Slice Std.U8} {p stop : Std.Usize} {k text next}
    (h : verdef_at (σ := σ) nm d strings (p,stop) = ok (.Ok (k,text,next))) :
    Defines (bytes d.val) strings.val stop.val p.val k.val text.val (next.map UScalar.val) := by
  unfold verdef_at at h
  dsimp only at h
  peel h with i cast
  have i_ : i.val = p.val := by rw [← same cast]; exact widened64 _
  peel h with r first
  pass h with t e
  subst e
  peel h with vd read
  obtain ⟨fits,vd_⟩ := record_ok host layouts.verdef first (by decide) read
  rw [i_] at fits vd_
  skip h with form
  skip h with count
  peel h with i1 size
  have i1_ := layouts.verdef.size _ size
  peel h with i2 small
  skip h with least
  peel h with i3 cast3
  have i3_ : i3.val = vd.vd_aux.val := by rw [← same cast3]; exact widened _
  peel h with o plus_
  peel h with r1 kept
  pass h with q e
  subst e
  obtain rfl := given kept
  have q_ := added plus_
  peel h with i4 size4
  have i4_ := layouts.verdaux.size _ size4
  peel h with o1 plus1
  peel h with b1 far
  skip h with near
  have near : b1 = false := by simpa using near
  subst near
  obtain ⟨x,e,past⟩ := beyond far
  subst e
  have x_ := added plus1
  have far : ¬ x > stop := by
    simpa [verdef_at.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once] using past
  peel h with i5 cast5
  have i5_ : i5.val = q.val := by rw [← same cast5]; exact widened64 _
  peel h with r2 second
  pass h with t2 e
  subst e
  peel h with aux read2
  obtain ⟨fits2,aux_⟩ := record_ok host layouts.verdaux second (by decide) read2
  rw [i5_] at fits2 aux_
  peel h with i6 cast6
  peel h with o2 named
  peel h with r3 kept3
  pass h with text' e
  subst e
  obtain rfl := given kept3
  obtain ⟨in_,text_⟩ := name_ok host named
  have i6_ : i6.val = aux.vda_name.val := by
    rw [← same cast6,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans aux.vda_name.hBounds (by decide))
  have form_ : vd.vd_version = 1#u16 := by simpa only [bne_iff_ne,ne_eq,not_not] using form
  have aux_at : vd.vd_aux.val = number (bytes d.val) (p.val+12) 4 := by rw [vd_.aux,cell fits (by decide)]
  have next_at : vd.vd_next.val = number (bytes d.val) (p.val+16) 4 := by rw [vd_.next,cell fits (by decide)]
  have label_at : aux.vda_name.val = number (bytes d.val) (p.val + number (bytes d.val) (p.val+12) 4) 4 := by
    rw [aux_.label,cell fits2 (by decide),q_,i3_,aux_at,Nat.add_zero]
  have stop_ : x.val ≤ stop.val := by scalar_tac
  have done {n : Option Std.Usize} (e : ok (core.result.Result.Ok (vd.vd_ndx,text',n)) =
        (ok (.Ok (k,text,next)) : Result (core.result.Result (Std.U16 × Slice Std.U8 × Option Std.Usize) anyhow.Error)))
      (leads : n.map UScalar.val = if vd.vd_next.val = 0 then none else some (p.val + vd.vd_next.val))
      (room : ∀ q ∈ n, q.val + 20 ≤ stop.val) :
      Defines (bytes d.val) strings.val stop.val p.val k.val text.val (next.map UScalar.val) := by
    obtain ⟨rfl,rfl,rfl⟩ : vd.vd_ndx = k ∧ text' = text ∧ n = next := by simpa using same e
    refine ⟨?_,by simpa using fits,by omega,?_,?_,?_,by rw [leads,next_at],?_⟩
    · have : vd.vd_version.val = 1 := by rw [form_]; rfl
      rw [← this,vd_.form,cell fits (by decide),Nat.add_zero]
    · rw [vd_.index,cell fits (by decide)]
    · rw [← label_at,← i6_]; exact in_
    · rw [text_,i6_,label_at]
    · intro q mem
      obtain ⟨y,here,rfl⟩ := Option.map_eq_some_iff.mp mem
      exact room y here
  rcases tested h with ⟨last,h⟩ | ⟨more,h⟩
  · exact done h (by rw [last]; rfl) (by simp)
  peel h with i7 cast7
  have i7_ : i7.val = vd.vd_next.val := by rw [← same cast7]; exact widened _
  peel h with o3 plus3
  peel h with r4 kept4
  pass h with w e
  subst e
  obtain rfl := given kept4
  have w_ := added plus3
  peel h with o4 plus4
  peel h with b2 far2
  skip h with near2
  have near2 : b2 = false := by simpa using near2
  subst near2
  obtain ⟨y,e,past2⟩ := beyond far2
  subst e
  have y_ := added plus4
  have far2 : ¬ y > stop := by
    simpa [verdef_at.closure_4.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once] using past2
  have more : vd.vd_next.val ≠ 0 := by scalar_tac
  refine done h ?_ ?_
  · rw [ite_eq_right more,Option.map_some,w_,i7_]
  · intro q mem
    obtain rfl : w = q := by simpa using mem
    have : y.val ≤ stop.val := by scalar_tac
    omega

/-- The records from `p` on, in order, and where the next one is. -/
inductive Walk (b : ByteArray) (strings : List Std.U8) (stop p : Nat) : List (Nat × List Std.U8) → Option Nat → Prop
  | start : Walk b strings stop p [] (some p)
  | step {rows q k text next} : Walk b strings stop p rows (some q) → Defines b strings stop q k text next →
      Walk b strings stop p (rows ++ [(k,text)]) next

theorem Walk.alone {b strings stop p q} (h : Walk b strings stop p [] (some q)) : q = p := by
  generalize e : ([] : List (Nat × List Std.U8)) = rows at h
  generalize e' : some q = o at h
  cases h with
  | start => exact Option.some.inj e'
  | step => simp at e

/-- Each index has the name of the last record with it. -/
def Tabled (names : List (Option (Slice Std.U8))) (rows : List (Nat × List Std.U8)) : Prop :=
  ∀ i, (held names i).map (·.val) = rows.reverse.lookup i

theorem Tabled.put {names w : alloc.vec.Vec (Option (Slice Std.U8))} {rows k text} {copy : core.marker.Copy (Slice Std.U8)}
    (h : Tabled names.val rows) (stored : put_version copy names k text = ok w) : Tabled w.val (rows ++ [(k.val,text.val)]) := by
  intro i
  rw [put_exact copy stored i,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.lookup_cons]
  by_cases e : i = k.val
  · simp [e]
  · rw [ite_eq_right e,h i]
    simp [show (i == k.val) = false by simpa using e]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- One round of the loop. -/
theorem verdef_round (host : Host σ) (layouts : DefinedLayouts σ) {nm : Str} {d strings : Slice Std.U8} {size pos stop : Std.Usize}
    {names r} (size_ : size.val = 20) (h : parse_verdef_loop.body (σ := σ) size nm d strings stop names pos = ok r) :
    (stop.val < pos.val + 20 ∧ r = .done (.Ok names)) ∨ (∃ e, r = .done (.Err e)) ∨
      ∃ (k : Std.U16) (text : Slice Std.U8) (next : Option Std.Usize) (w : alloc.vec.Vec (Option (Slice Std.U8))),
        Defines (bytes d.val) strings.val stop.val pos.val k.val text.val (next.map UScalar.val) ∧
        (∀ rows, Tabled names.val rows → Tabled w.val (rows ++ [(k.val,text.val)])) ∧
        r = next.elim (.done (.Ok w)) (fun q => .cont (w,q)) := by
  unfold parse_verdef_loop.body at h
  peel h with i1 sum
  have i1_ : i1.val ≤ pos.val + 20 := by
    rw [← size_]
    first
      | exact Nat.le_of_eq (plus sum)
      | (rw [← same sum,Std.Usize.wrapping_add_val_eq]; exact Nat.mod_le _ _)
  rcases tested h with ⟨_,h⟩ | ⟨far,h⟩
  · peel h with r1 found
    peel h with cf go
    obtain ⟨⟨k,text,next⟩,e,shape⟩ | ⟨e,_,shape⟩ := branched.mp go
    · subst e; subst shape
      dsimp only at h
      peel h with w stored
      refine .inr (.inr ⟨k,text,next,w,verdef_at_ok host layouts found,fun rows t => t.put stored,?_⟩)
      cases next <;> exact (same h).symm
    · subst shape
      dsimp only at h
      peel h with r2 back
      have : r = .done r2 := (same h).symm
      cases r2 with
      | Err e' => exact .inr (.inl ⟨e',this⟩)
      | Ok v => exact (residual back).elim
  · refine .inl ⟨?_,(same h).symm⟩
    have : ¬ i1.val ≤ stop.val := far
    omega

/-- The loop over the records ends behind the last one, or finds no room for the first. -/
theorem verdef_loop_ok (host : Host σ) (layouts : DefinedLayouts σ) {nm : Str} {d strings : Slice Std.U8} {size base stop : Std.Usize}
    {names} (size_ : size.val = 20)
    (h : parse_verdef_loop (σ := σ) size nm d (alloc.vec.Vec.new (Option (Slice Std.U8))) strings stop base = ok (.Ok names)) :
    ∃ rows, Tabled names.val rows ∧ (Walk (bytes d.val) strings.val stop.val base.val rows none ∨
      rows = [] ∧ stop.val < base.val + 20) := by
  unfold parse_verdef_loop at h
  refine loop_ok
    (fun (x : alloc.vec.Vec (Option (Slice Std.U8)) × Std.Usize) =>
      ∃ rows, Tabled x.1.val rows ∧ Walk (bytes d.val) strings.val stop.val base.val rows (some x.2.val) ∧
        (rows = [] ∨ x.2.val + 20 ≤ stop.val))
    (fun x => stop.val - x.2.val)
    (fun r => ∀ names, r = .Ok names → ∃ rows, Tabled names.val rows ∧
      (Walk (bytes d.val) strings.val stop.val base.val rows none ∨ rows = [] ∧ stop.val < base.val + 20))
    ?_ ?_ _ _ ⟨[],by intro i; simp [held,alloc.vec.Vec.new],.start,.inl rfl⟩ h names rfl
  · rintro ⟨names,pos⟩ ⟨names',pos'⟩ ⟨rows,tabled,walk,_⟩ run
    obtain ⟨_,e⟩ | ⟨_,e⟩ | ⟨k,text,next,w,defines,put,e⟩ := verdef_round host layouts size_ run
    · cases e
    · cases e
    cases next with
    | none => cases e
    | some q =>
      obtain ⟨rfl,rfl⟩ : names' = w ∧ pos' = q := by simpa using e
      have room := defines.room pos'.val (by simp)
      have leads := defines.leads
      simp only [Option.map_some] at leads
      split at leads
      · cases leads
      have leads := Option.some.inj leads
      exact ⟨⟨_,put rows tabled,.step walk defines,.inr room⟩,by dsimp only; omega⟩
  · rintro ⟨names,pos⟩ r ⟨rows,tabled,walk,room⟩ run names' rfl
    obtain ⟨far,e⟩ | ⟨_,e⟩ | ⟨k,text,next,w,defines,put,e⟩ := verdef_round host layouts size_ run
    · obtain rfl : names' = names := by simpa using e
      rcases room with none_ | room
      · subst none_
        refine ⟨[],tabled,.inr ⟨rfl,?_⟩⟩
        rwa [walk.alone] at far
      · dsimp only at room far; omega
    · simp at e
    cases next with
    | none =>
      obtain rfl : names' = w := by simpa using e
      exact ⟨_,put rows tabled,.inl (.step walk defines)⟩
    | some q => cases e

/-- The first section of a kind. -/
theorem kind_found {hs : Slice bald_elf_abi.Shdr} {F : Type} {inst : core.ops.function.FnMut F bald_elf_abi.Shdr Bool} {f : F} {kind : Std.U32}
    {i o it} (test : ∀ a, inst.call_mut f a = ok (decide (a.sh_type = kind),f)) (iter : core.slice.Slice.iter hs = ok i)
    (found : core.slice.iter.IteratorSliceIter.find inst i f = ok (o,it)) : o = hs.val.find? (·.sh_type = kind) := by
  obtain ⟨j,run⟩ := IteratorStream.find (core.iter.traits.iterator.IteratorSliceIter bald_elf_abi.Shdr) inst f _ test (IteratorStream.slice hs)
  obtain rfl := same iter
  unfold core.slice.iter.IteratorSliceIter.find at found
  simpa using congrArg Prod.fst (same (found.symm.trans run))

/-- A string table is kept if zero bytes bound it. An empty one stands for the empty name. -/
theorem validated {nm what : Str} {t v : Slice Std.U8}
    (h : bald_elf_string_table.validate_elf_string_table nm t what = ok (.Ok v)) : v.val = t.val ∨ t.val = [] ∧ v.val = [0#u8] := by
  unfold bald_elf_string_table.validate_elf_string_table at h
  peel h with b ends
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · cases same h; exact .inl rfl
  peel h with e empty
  need h with yes
  cases same h
  refine .inr ⟨?_,by simp [bald_binary_read.nul_strings.EMPTY_NAMES]⟩
  rw [yes] at empty
  simpa [core.slice.Slice.is_empty] using empty

/-- What the parser reads from `.gnu.version_d`: nothing without the section. Its names are those of the string table
that the section links to. -/
theorem parse_verdef_ok (host : Host σ) (layouts : DefinedLayouts σ) {nm : Str} {d : Slice Std.U8} {hs : Slice bald_elf_abi.Shdr} {names}
    (h : parse_verdef (σ := σ) nm d hs = ok (.Ok names)) :
    match hs.val.find? (·.sh_type = bald_elf_types.SHT_GNU_VERDEF) with
    | none => names.val = []
    | some x => ∃ (t : bald_elf_abi.Shdr) (strings : Slice Std.U8) (rows : List (Nat × List Std.U8)),
        hs.val[x.sh_link.val]? = some t ∧ t.sh_type.val = 3 ∧ t.sh_offset.val + t.sh_size.val ≤ d.val.length ∧
        (strings.val = field d.val t.sh_offset.val t.sh_size.val ∨ (t.sh_size.val = 0 ∧ strings.val = [0#u8])) ∧
        x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧ Tabled names.val rows ∧
        (Walk (bytes d.val) strings.val (x.sh_offset.val + x.sh_size.val) x.sh_offset.val rows none ∨ rows = [] ∧ x.sh_size.val = 0) := by
  unfold parse_verdef at h
  peel h with i iter
  peel h with p found
  obtain ⟨o,it⟩ := p
  have o_ := kind_found (kind := bald_elf_types.SHT_GNU_VERDEF) (fun a => rfl) iter found
  rw [← o_]
  cases o with
  | none => cases same h; rfl
  | some x =>
    dsimp only at h ⊢
    peel h with i1 cast1
    have i1_ : i1.val = x.sh_link.val := by rw [← same cast1]; exact widened _
    peel h with o1 get
    peel h with r kept
    pass h with t e
    subst e
    obtain rfl := given kept
    have here : hs.val[x.sh_link.val]? = some t := by
      rw [← i1_]
      simpa [core.slice.Slice.get,core.slice.index.Usize.get] using get
    skip h with kind
    have kind : t.sh_type = bald_elf_types.SHT_STRTAB := by simpa only [bne_iff_ne,ne_eq,not_not] using kind
    peel h with start cast2
    have start_ : start.val = t.sh_offset.val := by rw [← same cast2]; exact host.kept _
    peel h with size cast3
    have size_ : size.val = t.sh_size.val := by rw [← same cast3]; exact host.kept _
    peel h with o2 plus2
    peel h with o3 cut
    peel h with r1 kept1
    pass h with table e
    subst e
    obtain rfl := given kept1
    cases o2 with
    | none => simp [core.option.Option.and_then] at cut
    | some z =>
    have z_ := added plus2
    obtain ⟨_,le,table_⟩ := piece_ok (by simpa [core.option.Option.and_then,
      parse_verdef.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared1SliceU8.call_once] using cut)
    peel h with r2 valid
    pass h with strings e
    subst e
    peel h with base cast4
    have base_ : base.val = x.sh_offset.val := by rw [← same cast4]; exact host.kept _
    peel h with length cast5
    have length_ : length.val = x.sh_size.val := by rw [← same cast5]; exact host.kept _
    peel h with o4 plus4
    peel h with o5 inside
    peel h with r3 kept3
    pass h with stop e
    subst e
    obtain rfl := given kept3
    cases o4 with
    | none => simp [core.option.Option.filter] at inside
    | some z' =>
    have z'_ := added plus4
    have inside : z' = stop ∧ stop.val ≤ d.val.length := by
      simp only [core.option.Option.filter,parse_verdef.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once] at inside
      simp only [Aeneas.Std.bind_ok] at inside
      split at inside
      · rename_i le
        obtain rfl := Option.some.inj (same inside)
        exact ⟨rfl,by simpa using le⟩
      · cases same inside
    obtain ⟨rfl,inside⟩ := inside
    peel h with i4 size4
    have i4_ := layouts.verdef.size _ size4
    peel h with i5 cast6
    have i5_ : i5.val = 20 := by rw [← same cast6,widened64,i4_]
    skip h with guard_
    obtain ⟨rows,tabled,walk⟩ := verdef_loop_ok host layouts i4_ h
    have stop_ : z'.val = x.sh_offset.val + x.sh_size.val := by omega
    refine ⟨t,strings,rows,here,by rw [kind]; simp [bald_elf_types.SHT_STRTAB],by omega,?_,by omega,tabled,?_⟩
    · have table_ : table.val = field d.val t.sh_offset.val t.sh_size.val := by
        rw [table_,start_]; congr 1; omega
      rcases validated valid with eq | ⟨none_,one⟩
      · exact .inl (eq.trans table_)
      · refine .inr ⟨?_,one⟩
        have := congrArg List.length (table_.symm.trans none_)
        simp [field] at this
        omega
    · rw [← stop_,← base_]
      rcases walk with walk | ⟨none_,short⟩
      · exact .inl walk
      · refine .inr ⟨none_,?_⟩
        by_contra some_
        apply guard_
        have a : x.sh_size ≠ 0#u64 := fun e => some_ (by rw [e]; rfl)
        have b : x.sh_size < i5 := by
          show x.sh_size.val < i5.val
          omega
        simp [a,b]

#print axioms verdef_at_ok
#print axioms verdef_loop_ok
#print axioms parse_verdef_ok
end bald_dynamic.bald_dso_tables
