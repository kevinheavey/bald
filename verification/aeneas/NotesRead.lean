import CacheFields
import NotesImage

/-! The shipped reader of the notes. A step gives a record exactly if it lies inside the notes and its path is
text, and what it gives is what the bytes say. -/
open Aeneas Aeneas.Std Result
namespace NotesRead
open CacheImage CacheFields NotesImage bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format bald_input_cache_writer.bald_input_cache_notes
set_option linter.unusedSimpArgs false

/-- A path that Rust accepts as text. -/
def Text (p : Bytes) : Prop := (⟨(p.map fun b => b.val.toUInt8).toArray⟩ : ByteArray).validateUTF8 = true

/-- A record that the reader accepts at `a`. -/
def Fits (head : Nat) (d : Bytes) (a : Nat) (p : Bytes) : Prop := PathAt head d a p ∧ Text p

theorem up_exact (v : Std.Usize) (h : v.val + 8 ≤ Std.Usize.max) :
    ∃ r, core.num.Usize.next_multiple_of v 8#usize = ok r ∧ r.val = up v.val := by
  have spec := UScalar.checked_next_multiple_of_spec v 8#usize
  have same : UScalar.roundUp v.val (8#usize : Std.Usize).val = up v.val := by
    simp only [UScalar.roundUp,up,UScalar.ofNatCore_val_eq]; omega
  have small : up v.val ≤ v.val + 7 := by unfold up; omega
  rw [same] at spec
  cases e : UScalar.checked_next_multiple_of v 8#usize with
  | none => rw [e] at spec; rcases spec with z | z
            · simp at z
            · have : UScalar.max .Usize = Std.Usize.max := by scalar_tac
              omega
  | some r => rw [e] at spec; exact ⟨r,by simp only [core.num.Usize.next_multiple_of,UScalar.next_multiple_of,e],spec.2⟩

theorem add_exact (a b : Std.Usize) : (a.val + b.val ≤ Std.Usize.max ∧ ∃ m, lift (Std.Usize.checked_add a b) = ok (some m) ∧ m.val = a.val + b.val) ∨
    (Std.Usize.max < a.val + b.val ∧ lift (Std.Usize.checked_add a b) = ok none) := by
  have sum := Std.Usize.checked_add_bv_spec a b
  cases e : Std.Usize.checked_add a b with
  | none => rw [e] at sum; exact .inr ⟨sum,rfl⟩
  | some m => rw [e] at sum; exact .inl ⟨sum.1,m,rfl,sum.2.1⟩

private theorem then_step {α β : Type} (b : Bool) (x : α) (f : Option α → Result β) :
    (do let o ← core.bool.Bool.then_some b x; f o) = f (if b then some x else none) := by simp only [core.bool.Bool.then_some,bind_ok,bind_tc_ok]

private theorem text_step {β : Type} (s : Slice Std.U8) (f : core.ops.control_flow.ControlFlow (Option Never) Std.Str → Result β) :
    (do let r ← core.str.converts.from_utf8 s
        let o ← core.result.Result.ok r
        let c ← core.option.Try.branch o
        f c) = f (if (Str.utf8 s).validateUTF8 = true then .Continue s else .Break none) := by
  by_cases h : (Str.utf8 s).validateUTF8 = true
  · simp only [core.str.converts.from_utf8,h,ite_true,core.result.Result.ok,bind_ok,bind_tc_ok]; exact some_step s f
  · simp only [core.str.converts.from_utf8,h,ite_false,Bool.false_eq_true,core.result.Result.ok,none_try,bind_ok,bind_tc_ok]

/-- One record. The cursor moves on only past a whole record. -/
theorem record_exact (head : Std.Usize) (c : CacheNotesCursor) (big : 4 ≤ head.val) (top : c.data.val.length + 8 ≤ Std.Usize.max) :
    ∃ o c', CacheNotesCursor.record_path head c = ok (o,c') ∧ c'.data = c.data ∧ c'.file_offset = c.file_offset ∧
      ((∃ s k, o = some (s,k) ∧ k.val = c.position.val + head.val ∧ Fits head.val c.data.val c.position.val s.val ∧
          c'.position.val = next head.val c.position.val s.val) ∨
        (o = none ∧ ¬ ∃ p, Fits head.val c.data.val c.position.val p)) := by
  have none_fits : ∀ {x : Nat}, (∀ p, next head.val c.position.val p ≤ c.data.val.length → num c.data.val c.position.val 4 = p.length → x ≤ c.data.val.length) →
      c.data.val.length < x → ¬ ∃ p, Fits head.val c.data.val c.position.val p := fun h l ⟨p,f,_⟩ => by
    have := h p f.room f.count; omega
  have bound : ∀ p, next head.val c.position.val p ≤ c.data.val.length → c.position.val + head.val + p.length ≤ c.data.val.length :=
    fun p h => Nat.le_trans (next_le _ _ _) h
  unfold CacheNotesCursor.record_path
  rcases add_exact c.position head with ⟨_,k,run,kv⟩ | ⟨over,run⟩
  swap
  · exact ⟨none,c,by follow [↓known run],rfl,rfl,.inr ⟨rfl,none_fits (x := c.position.val + head.val) (fun p h _ => by have := bound p h; omega) (by omega)⟩⟩
  by_cases inside : k.val ≤ c.data.val.length
  swap
  · have t : k > c.data.len := by change c.data.len.val < k.val; simpa using inside
    exact ⟨none,c,by follow [↓known run,t,↓reduceIte],rfl,rfl,.inr ⟨rfl,none_fits (x := k.val) (fun p h _ => by have := bound p h; omega) (by omega)⟩⟩
  have t : ¬ k > c.data.len := by change ¬ c.data.len.val < k.val; simpa using inside
  have count := read32 c.data c.position (by omega)
  have cv : (UScalar.cast .Usize (w32 c.data c.position.val)).val = num c.data.val c.position.val 4 := by rw [count_val,w32_val]
  rcases add_exact k (UScalar.cast .Usize (w32 c.data c.position.val)) with ⟨_,m,run2,mv⟩ | ⟨over,run2⟩
  swap
  · refine ⟨none,c,by follow [↓known run,t,↓reduceIte,↓known count,↓known run2],rfl,rfl,.inr ⟨rfl,fun ⟨p,f,_⟩ => ?_⟩⟩
    have := bound p f.room; have := f.count; omega
  rw [cv] at mv
  obtain ⟨o,cut,spec⟩ := get_exact c.data k m
  by_cases fits : m.val ≤ c.data.val.length
  swap
  · rw [ite_eq_right (by omega)] at spec; subst spec
    refine ⟨none,c,by follow [↓known run,t,↓reduceIte,↓known count,↓known run2,↓known cut],rfl,rfl,.inr ⟨rfl,fun ⟨p,f,_⟩ => ?_⟩⟩
    have := bound p f.room; have := f.count; omega
  rw [ite_eq_left (by omega)] at spec
  obtain ⟨s,rfl,sv⟩ := spec
  have sv : s.val = part c.data.val (c.position.val + head.val) (num c.data.val c.position.val 4) := by rw [sv,kv]; congr 1; omega
  have slen : s.val.length = num c.data.val c.position.val 4 := by rw [sv]; exact part_length _ _ _ (by omega)
  have sole : ∀ p, Fits head.val c.data.val c.position.val p → p = s.val := fun p f => by rw [sv,f.1.count]; exact f.1.path.symm
  obtain ⟨r,round,rv⟩ := up_exact m (by omega)
  have rv : r.val = next head.val c.position.val s.val := by rw [rv,mv,kv,next,slen]
  by_cases text : (Str.utf8 s).validateUTF8 = true
  swap
  · refine ⟨none,c,?_,rfl,rfl,.inr ⟨rfl,fun ⟨p,f⟩ => text (by have := f.2; rw [sole p f] at this; exact this)⟩⟩
    follow [↓known run,t,↓reduceIte,↓known count,↓known run2,↓known cut,↓text_step,text,Bool.false_eq_true,err_option]
  by_cases room : r.val ≤ c.data.val.length
  · refine ⟨some (s,k),{ c with position := r },?_,rfl,rfl,.inl ⟨s,k,rfl,kv,⟨⟨slen.symm,by rw [slen,← sv],by rw [← rv]; exact room⟩,text⟩,rv⟩⟩
    have t2 : r ≤ c.data.len := by change r.val ≤ c.data.len.val; simpa using room
    follow [↓known run,t,↓reduceIte,↓known count,↓known run2,↓known cut,↓text_step,text,↓known round,↓then_step,t2,decide_true]
  · refine ⟨none,{ c with position := r },?_,rfl,rfl,.inr ⟨rfl,fun ⟨p,f⟩ => room (by rw [rv,← sole p f]; exact f.1.room)⟩⟩
    have t2 : ¬ r ≤ c.data.len := by change ¬ r.val ≤ c.data.len.val; simpa using room
    follow [↓known run,t,↓reduceIte,↓known count,↓known run2,↓known cut,↓text_step,text,↓known round,↓then_step,t2,decide_false,Bool.false_eq_true]

/-- What a step over a file note gives: its fields, and where they are in the cache. -/
structure Views (c : CacheNotesCursor) (v : CacheNoteView) (n : Note) : Prop where
  note : n = ⟨v.path.val,v.stamp.val,v.size.val,v.mtime_ns.val,v.content_hash.val⟩
  sizeAt : v.size_field_offset.val = c.file_offset.val + c.position.val + 8
  mtimeAt : v.mtime_field_offset.val = c.file_offset.val + c.position.val + 16
  hashAt : v.content_hash_field_offset.val = c.file_offset.val + c.position.val + 24
  pathAt : v.path_field_offset.val = c.file_offset.val + c.position.val + 32

/-- **A step over a file note.** -/
theorem note_exact (c : CacheNotesCursor) (top : c.file_offset.val + c.data.val.length + 8 ≤ Std.Usize.max) :
    ∃ o c', CacheNotesCursor.next_note c = ok (o,c') ∧ c'.data = c.data ∧ c'.file_offset = c.file_offset ∧
      ((∃ v n, o = some v ∧ Views c v n ∧ NoteAt c.data.val c.position.val n ∧ Text n.path ∧ c'.position.val = next 32 c.position.val n.path) ∨
        (o = none ∧ ¬ ∃ n, NoteAt c.data.val c.position.val n ∧ Text n.path)) := by
  obtain ⟨o,c',run,data,offset,⟨s,k,rfl,kv,fits,pos⟩ | ⟨rfl,no⟩⟩ := record_exact 32#usize c (by decide) (by omega)
  swap
  · refine ⟨none,c',?_,data,offset,.inr ⟨rfl,fun ⟨n,h,t⟩ => no ⟨n.path,h.path,t⟩⟩⟩
    unfold CacheNotesCursor.next_note
    follow [↓known run]
  have room := Nat.le_trans (next_le _ _ _) fits.1.room
  simp only [UScalar.ofNatCore_val_eq] at room kv fits pos
  obtain ⟨a8,r8,z8,v8⟩ := Straight.plusSize c.position 8#usize (by scalar_tac)
  have z8 : lift (Std.Usize.wrapping_add c.position 8#usize) = ok a8 := congrArg ok z8
  obtain ⟨a16,r16,z16,v16⟩ := Straight.plusSize c.position 16#usize (by scalar_tac)
  have z16 : lift (Std.Usize.wrapping_add c.position 16#usize) = ok a16 := congrArg ok z16
  obtain ⟨a4,r4,z4,v4⟩ := Straight.plusSize c.position 4#usize (by scalar_tac)
  have z4 : lift (Std.Usize.wrapping_add c.position 4#usize) = ok a4 := congrArg ok z4
  obtain ⟨a24,r24,z24,v24⟩ := Straight.plusSize c.position 24#usize (by scalar_tac)
  have z24 : lift (Std.Usize.wrapping_add c.position 24#usize) = ok a24 := congrArg ok z24
  simp only [UScalar.ofNatCore_val_eq] at v8 v16 v4 v24
  have g8 := read64 c'.data a8 (by rw [data]; omega)
  have g16 := read64 c'.data a16 (by rw [data]; omega)
  have g4 := read32 c'.data a4 (by rw [data]; omega)
  have g24 := read64 c'.data a24 (by rw [data]; omega)
  have field : ∀ x : Std.Usize, x.val ≤ 32 → ∃ m, CacheNotesCursor.next_note.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call (c'.file_offset,c.position) x = ok (some m) ∧
      m.val = c.file_offset.val + c.position.val + x.val := fun x small => by
    rcases add_exact c'.file_offset c.position with ⟨_,m,run,mv⟩ | ⟨over,_⟩
    swap
    · rw [offset] at over; omega
    rcases add_exact m x with ⟨_,n,run2,nv⟩ | ⟨over,_⟩
    swap
    · rw [mv,offset] at over; omega
    refine ⟨n,?_,by rw [nv,mv,offset]⟩
    simp only [CacheNotesCursor.next_note.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionUsize.call]
    follow [↓known run]
    exact run2
  obtain ⟨f8,q8,w8⟩ := field 8#usize (by decide)
  obtain ⟨f16,q16,w16⟩ := field 16#usize (by decide)
  obtain ⟨f24,q24,w24⟩ := field 24#usize (by decide)
  rcases add_exact c'.file_offset k with ⟨_,p,run2,pv⟩ | ⟨over,_⟩
  swap
  · rw [offset] at over; omega
  refine ⟨_,c',?_,data,offset,.inl ⟨⟨s,w64 c'.data a8.val,w64 c'.data a16.val,w32 c'.data a4.val,w64 c'.data a24.val,f8,f16,f24,p⟩,_,rfl,
    ⟨rfl,w8,w16,w24,by change p.val = _; rw [pv,offset,kv]; omega⟩,⟨fits.1,?_,?_,?_,?_⟩,fits.2,pos⟩⟩
  · unfold CacheNotesCursor.next_note
    follow [↓known run,↓known r8,↓known z8,↓known g8,↓known r16,↓known z16,↓known g16,↓known r4,↓known z4,↓known g4,↓known r24,↓known z24,↓known g24,↓known q8,↓known q16,↓known q24,↓known run2]
  · change _ = (w32 c'.data a4.val).val; rw [w32_val,data,v4]
  · change _ = (w64 c'.data a8.val).val; rw [w64_val,data,v8]
  · change _ = (w64 c'.data a16.val).val; rw [w64_val,data,v16]
  · change _ = (w64 c'.data a24.val).val; rw [w64_val,data,v24]

/-- **A step over a path.** -/
theorem path_exact (c : CacheNotesCursor) (top : c.file_offset.val + c.data.val.length + 8 ≤ Std.Usize.max) :
    ∃ o c', CacheNotesCursor.next_path c = ok (o,c') ∧ c'.data = c.data ∧ c'.file_offset = c.file_offset ∧
      ((∃ v, o = some v ∧ v.field_offset.val = c.file_offset.val + c.position.val + 8 ∧ Fits 8 c.data.val c.position.val v.path.val ∧
          c'.position.val = next 8 c.position.val v.path.val) ∨
        (o = none ∧ ¬ ∃ p, Fits 8 c.data.val c.position.val p)) := by
  obtain ⟨o,c',run,data,offset,⟨s,k,rfl,kv,fits,pos⟩ | ⟨rfl,no⟩⟩ := record_exact 8#usize c (by decide) (by omega)
  swap
  · refine ⟨none,c',?_,data,offset,.inr ⟨rfl,no⟩⟩
    unfold CacheNotesCursor.next_path
    follow [↓known run]
  have room := Nat.le_trans (next_le _ _ _) fits.1.room
  simp only [UScalar.ofNatCore_val_eq] at room kv fits pos
  rcases add_exact c'.file_offset k with ⟨_,p,run2,pv⟩ | ⟨over,_⟩
  swap
  · rw [offset] at over; omega
  refine ⟨_,c',?_,data,offset,.inl ⟨⟨s,p⟩,rfl,by change p.val = _; rw [pv,offset,kv]; omega,fits,pos⟩⟩
  unfold CacheNotesCursor.next_path
  follow [↓known run,↓known run2]

private theorem times (a b : Std.Usize) : (a.val * b.val ≤ Std.Usize.max ∧ ∃ m, lift (Std.Usize.checked_mul a b) = ok (some m) ∧ m.val = a.val * b.val) ∨
    (Std.Usize.max < a.val * b.val ∧ lift (Std.Usize.checked_mul a b) = ok none) := by
  have sum := Std.Usize.checked_mul_bv_spec a b
  cases e : Std.Usize.checked_mul a b with
  | none => rw [e] at sum; exact .inr ⟨sum,rfl⟩
  | some m => rw [e] at sum; exact .inl ⟨sum.1,m,rfl,sum.2.1⟩

/-- **Opening the notes.** They have to be long enough for the records that they count. -/
theorem open_exact (d : Slice Std.U8) (at_ : Std.Usize) : ∃ o, DecodedCacheNotes.decode d at_ = ok o ∧
    ((∃ x, o = some x ∧ x.cursor = ⟨d,at_,16#usize⟩ ∧ 16 ≤ d.val.length ∧ x.counts.notes.val = num d.val 0 4 ∧ x.counts.misses.val = num d.val 4 4 ∧
        x.counts.direct_inputs.val = num d.val 8 4) ∨
      (o = none ∧ d.val.length < 16 + num d.val 0 4 * 32 + (num d.val 4 4 + num d.val 8 4) * 8)) := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  unfold DecodedCacheNotes.decode
  simp only [global_simps]
  by_cases long : 16 ≤ d.val.length
  swap
  · have t : d.len < 16#usize := by change d.len.val < 16; simpa using long
    exact ⟨none,by follow [t,↓reduceIte],.inr ⟨rfl,by omega⟩⟩
  have t : ¬ d.len < 16#usize := by change ¬ d.len.val < 16; simpa using long
  have r0 := read32 d 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have r4 := read32 d 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have r8 := read32 d 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have v0 : (UScalar.cast .Usize (w32 d 0)).val = num d.val 0 4 := by rw [count_val,w32_val]
  have v4 : (UScalar.cast .Usize (w32 d 4)).val = num d.val 4 4 := by rw [count_val,w32_val]
  have v8 : (UScalar.cast .Usize (w32 d 8)).val = num d.val 8 4 := by rw [count_val,w32_val]
  simp only [UScalar.ofNatCore_val_eq] at r0 r4 r8
  rcases times (UScalar.cast .Usize (w32 d 0)) 32#usize with ⟨_,a,ra,av⟩ | ⟨over,ra⟩
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra],.inr ⟨rfl,?_⟩⟩
    rw [v0] at over; simp only [UScalar.ofNatCore_val_eq] at over; omega
  rcases add_exact (UScalar.cast .Usize (w32 d 4)) (UScalar.cast .Usize (w32 d 8)) with ⟨_,b,rb,bv⟩ | ⟨over,rb⟩
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra,↓known rb],.inr ⟨rfl,?_⟩⟩
    rw [v4,v8] at over; omega
  rcases times b 8#usize with ⟨_,e,re,ev⟩ | ⟨over,re⟩
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra,↓known rb,↓known re],.inr ⟨rfl,?_⟩⟩
    rw [bv,v4,v8] at over; simp only [UScalar.ofNatCore_val_eq] at over; omega
  rw [v0] at av; rw [v4,v8] at bv; rw [bv] at ev
  simp only [UScalar.ofNatCore_val_eq] at av ev
  rcases add_exact a e with ⟨_,f,rf,fv⟩ | ⟨over,rf⟩
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra,↓known rb,↓known re,↓known rf],.inr ⟨rfl,?_⟩⟩
    rw [av,ev] at over; omega
  rw [av,ev] at fv
  obtain ⟨g,rg,wg,gv⟩ := Straight.minusSize d.len 16#usize (by simpa using long)
  have wg : lift (Std.Usize.wrapping_sub d.len 16#usize) = ok g := congrArg ok wg
  have gv : g.val = d.val.length - 16 := by simpa using gv
  by_cases room : f.val ≤ g.val
  · have u : ¬ f > g := by change ¬ g.val < f.val; omega
    refine ⟨some ⟨⟨d,at_,16#usize⟩,⟨UScalar.cast .Usize (w32 d 0),UScalar.cast .Usize (w32 d 4),UScalar.cast .Usize (w32 d 8)⟩⟩,?_,
      .inl ⟨_,rfl,rfl,long,v0,v4,v8⟩⟩
    follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra,↓known rb,↓known re,↓known rf,↓known rg,↓known wg,u]
  · have u : f > g := by change g.val < f.val; omega
    exact ⟨none,by follow [t,↓reduceIte,↓known r0,↓known r4,↓known r8,↓known ra,↓known rb,↓known re,↓known rf,↓known rg,↓known wg,u],.inr ⟨rfl,by omega⟩⟩

/-- Steps over file notes, and over paths. -/
def Files (c : CacheNotesCursor) : List Note → CacheNotesCursor → Prop
  | [], e => c = e
  | n :: ns, e => ∃ v c', CacheNotesCursor.next_note c = ok (some v,c') ∧ Views c v n ∧ Files c' ns e
def Paths (c : CacheNotesCursor) : List Bytes → CacheNotesCursor → Prop
  | [], e => c = e
  | p :: ps, e => ∃ v c', CacheNotesCursor.next_path c = ok (some v,c') ∧ v.path.val = p ∧
      v.field_offset.val = c.file_offset.val + c.position.val + 8 ∧ Paths c' ps e

private theorem files_read {d : Slice Std.U8} {at_ : Std.Usize} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) : ∀ {ns : List Note} {c : CacheNotesCursor} {b : Nat},
    c.data = d → c.file_offset = at_ → NotesImage.Files d.val c.position.val ns b → (∀ n ∈ ns, Text n.path) →
      ∃ e, Files c ns e ∧ e.data = d ∧ e.file_offset = at_ ∧ e.position.val = b
  | [], c, b, data, off, h, _ => ⟨c,rfl,data,off,h⟩
  | n :: ns, c, b, data, off, h, text => by
    obtain ⟨o,c',run,data',off',⟨v,m,rfl,views,holds,_,pos⟩ | ⟨_,no⟩⟩ := note_exact c (by rw [data,off]; exact top)
    · rw [data] at holds
      obtain rfl := note_unique holds h.1
      obtain ⟨e,walk,rest⟩ := files_read top (c := c') (data'.trans data) (off'.trans off) (by rw [pos]; exact h.2) fun m mem => text m (List.mem_cons_of_mem _ mem)
      exact ⟨e,⟨v,c',run,views,walk⟩,rest⟩
    · exact absurd ⟨n,by rw [data]; exact h.1,text n List.mem_cons_self⟩ no

private theorem paths_read {d : Slice Std.U8} {at_ : Std.Usize} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) : ∀ {ps : List Bytes} {c : CacheNotesCursor} {b : Nat},
    c.data = d → c.file_offset = at_ → NotesImage.Paths d.val c.position.val ps b → (∀ p ∈ ps, Text p) →
      ∃ e, Paths c ps e ∧ e.data = d ∧ e.file_offset = at_ ∧ e.position.val = b
  | [], c, b, data, off, h, _ => ⟨c,rfl,data,off,h⟩
  | p :: ps, c, b, data, off, h, text => by
    obtain ⟨o,c',run,data',off',⟨v,rfl,field,fits,pos⟩ | ⟨_,no⟩⟩ := path_exact c (by rw [data,off]; exact top)
    · rw [data] at fits
      have same := path_unique fits.1 h.1
      obtain ⟨e,walk,rest⟩ := paths_read top (c := c') (data'.trans data) (off'.trans off) (by rw [pos,same]; exact h.2) fun m mem => text m (List.mem_cons_of_mem _ mem)
      exact ⟨e,⟨v,c',run,same,field,walk⟩,rest⟩
    · exact absurd ⟨p,by rw [data]; exact h.1,text p List.mem_cons_self⟩ no

private theorem files_said {d : Slice Std.U8} {at_ : Std.Usize} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) : ∀ {ns : List Note} {c e : CacheNotesCursor},
    c.data = d → c.file_offset = at_ → Files c ns e → NotesImage.Files d.val c.position.val ns e.position.val ∧ e.data = d ∧ e.file_offset = at_
  | [], c, e, data, off, h => by obtain rfl : c = e := h; exact ⟨rfl,data,off⟩
  | n :: ns, c, e, data, off, h => by
    obtain ⟨v,c1,run1,views1,walk⟩ := h
    obtain ⟨o,c',run,data',off',⟨w,m,rfl,views,holds,_,pos⟩ | ⟨rfl,_⟩⟩ := note_exact c (by rw [data,off]; exact top)
    · rw [run] at run1; simp only [Result.ok.injEq,Prod.mk.injEq,Option.some.injEq] at run1; obtain ⟨rfl,rfl⟩ := run1
      obtain rfl : n = m := views1.note.trans views.note.symm
      obtain ⟨rest,more⟩ := files_said top (data'.trans data) (off'.trans off) walk
      rw [data] at holds; rw [pos] at rest
      exact ⟨⟨holds,rest⟩,more⟩
    · rw [run] at run1; simp at run1

private theorem paths_said {d : Slice Std.U8} {at_ : Std.Usize} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) : ∀ {ps : List Bytes} {c e : CacheNotesCursor},
    c.data = d → c.file_offset = at_ → Paths c ps e → NotesImage.Paths d.val c.position.val ps e.position.val ∧ e.data = d ∧ e.file_offset = at_
  | [], c, e, data, off, h => by obtain rfl : c = e := h; exact ⟨rfl,data,off⟩
  | p :: ps, c, e, data, off, h => by
    obtain ⟨v,c1,run1,rfl,_,walk⟩ := h
    obtain ⟨o,c',run,data',off',⟨w,rfl,_,fits,pos⟩ | ⟨rfl,_⟩⟩ := path_exact c (by rw [data,off]; exact top)
    · rw [run] at run1; simp only [Result.ok.injEq,Prod.mk.injEq,Option.some.injEq] at run1; obtain ⟨rfl,rfl⟩ := run1
      obtain ⟨rest,more⟩ := paths_said top (data'.trans data) (off'.trans off) walk
      rw [data] at fits; rw [pos] at rest
      exact ⟨⟨fits.1,rest⟩,more⟩
    · rw [run] at run1; simp at run1

/-- A link opened the notes `d` and read as many records as they count, up to the end. -/
def ReadAs (d : Slice Std.U8) (at_ : Std.Usize) (n : Notes) : Prop :=
  ∃ x b c e, DecodedCacheNotes.decode d at_ = ok (some x) ∧ x.counts.notes.val = n.files.length ∧ x.counts.misses.val = n.misses.length ∧
    x.counts.direct_inputs.val = n.inputs.length ∧ Files x.cursor n.files b ∧ Paths b n.misses c ∧ Paths c n.inputs e ∧ CacheNotesCursor.is_finished e = ok true

private theorem finished (e : CacheNotesCursor) : CacheNotesCursor.is_finished e = ok (decide (e.position.val = e.data.val.length)) := by
  simp only [CacheNotesCursor.is_finished]
  congr 1
  by_cases h : e.position.val = e.data.val.length
  · have : e.position = e.data.len := UScalar.eq_of_val_eq (by simpa using h)
    simp [this]
  · have : e.position ≠ e.data.len := fun x => h (by rw [x]; simp)
    simp [h,this]

/-- **Notes read back as they were written.** -/
theorem notes_read {d : Slice Std.U8} {at_ : Std.Usize} {n : Notes} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) (holds : NotesHold d.val n)
    (files : ∀ m ∈ n.files, Text m.path) (misses : ∀ p ∈ n.misses, Text p) (inputs : ∀ p ∈ n.inputs, Text p) : ReadAs d at_ n := by
  obtain ⟨b,c,f,g,h⟩ := holds.rows
  obtain ⟨o,run,⟨x,rfl,cur,_,c1,c2,c3⟩ | ⟨_,short⟩⟩ := open_exact d at_
  · obtain ⟨e1,w1,d1,o1,p1⟩ := files_read top (c := x.cursor) (by rw [cur]) (by rw [cur]) (by rw [cur]; exact f) files
    obtain ⟨e2,w2,d2,o2,p2⟩ := paths_read top d1 o1 (by rw [p1]; exact g) misses
    obtain ⟨e3,w3,d3,_,p3⟩ := paths_read top d2 o2 (by rw [p2]; exact h) inputs
    exact ⟨x,e1,e2,e3,run,c1.trans holds.files,c2.trans holds.misses,c3.trans holds.inputs,w1,w2,w3,by rw [finished,d3,p3]; simp⟩
  · have := files_room f; have := paths_room g; have := paths_room h
    rw [holds.files,holds.misses,holds.inputs] at short; omega

/-- **Any other answer would be about other bytes.** What a link reads to the end is what the bytes store. -/
theorem notes_said {d : Slice Std.U8} {at_ : Std.Usize} {n : Notes} (top : at_.val + d.val.length + 8 ≤ Std.Usize.max) (read : ReadAs d at_ n) :
    NotesHold d.val n := by
  obtain ⟨x,b,c,e,run,l1,l2,l3,w1,w2,w3,done⟩ := read
  obtain ⟨o,run',⟨y,rfl,cur,long,c1,c2,c3⟩ | ⟨rfl,_⟩⟩ := open_exact d at_
  · rw [run] at run'; simp only [Result.ok.injEq,Option.some.injEq] at run'; subst run'
    obtain ⟨f,d1,o1⟩ := files_said top (by rw [cur]) (by rw [cur]) w1
    obtain ⟨g,d2,o2⟩ := paths_said top d1 o1 w2
    obtain ⟨h,d3,_⟩ := paths_said top d2 o2 w3
    rw [finished] at done
    have last : e.position.val = d.val.length := by rw [← d3]; simpa using done
    rw [last] at h; rw [cur] at f
    exact ⟨long,c1.symm.trans l1,c2.symm.trans l2,c3.symm.trans l3,_,_,f,g,h⟩
  · rw [run] at run'; simp at run'

#print axioms note_exact
#print axioms path_exact
#print axioms open_exact
#print axioms notes_read
#print axioms notes_said
end NotesRead
