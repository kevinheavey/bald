import FrameWriteRun
import FrameWritten

/-! `write_run` of `bald-output-eh-record` for records with any number of relocations: each lies at its place with the bytes that `FrameWritten` describes. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open FrameWriter (Static Here Ready fields relas row)
open FrameFields FrameWritten
open FrameWriteRun (Renders collects rowsOf spans run_exact)
namespace FrameWrittenRun
variable {σ : Type} [Foreign σ] [Calls σ]

theorem unsigned_inj : ∀ {a b : List Std.U8}, a.length = b.length → Stub.unsigned a = Stub.unsigned b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, len, eq => by
    have hx := x.hBounds
    have hy := y.hBounds
    simp only [UScalarTy.numBits] at hx hy
    simp only [Stub.unsigned] at eq
    have e : x = y := UScalar.eq_of_val_eq (by omega)
    rw [e,unsigned_inj (by simpa using len) (by omega : Stub.unsigned a = Stub.unsigned b)]

omit [Calls σ] in
/-- A record's description leaves no choice, apart from the bytes that `free` names. -/
theorem once {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan} {free : Nat → Prop} {raw a b : List Std.U8}
    (x : Wrote s frag place what free raw a) (y : Wrote s frag place what free raw b) (q : Nat) (is : ¬free q) : a[q]? = b[q]? := by
  classical
  by_cases h : ∃ i z, Row s frag i z ∧ ∃ k at_ v n, what i = some (k,at_,v,n) ∧ at_.val ≤ q ∧ q < at_.val+(width k).val
  · obtain ⟨i,z,rz,k,at_,v,n,plan,low,high⟩ := h
    obtain ⟨g,rel,f1,_,v1⟩ := x.field i z rz k at_ v n plan
    obtain ⟨g',rel',f2,_,v2⟩ := y.field i z rz k at_ v n plan
    rw [f1] at f2
    cases f2
    have same := unsigned_inj (a := (a.drop at_.val).take (width k).val) (b := (b.drop at_.val).take (width k).val) (by simp [x.length,y.length]) (v1.trans v2.symm)
    have := congrArg (·[q-at_.val]?) same
    simp only [List.getElem?_take,List.getElem?_drop,show q-at_.val < (width k).val by omega,ite_true,show at_.val+(q-at_.val) = q by omega] at this
    exact this
  · have none_ : ∀ i z, Row s frag i z → ∀ k at_ v n, what i = some (k,at_,v,n) → ¬(at_.val ≤ q ∧ q < at_.val+(width k).val) :=
      fun i z rz k at_ v n plan c => h ⟨i,z,rz,k,at_,v,n,plan,c.1,c.2⟩
    rw [x.other q is none_,y.other q is none_]

/-- `render` of record `i` leaves bytes for which `S` holds, and adds `new` to the rows of the table. `S` holds of at most one list. -/
structure Shows (c : FragContext (σ := σ)) (frags : Slice bald_layout_script_types.Frag) (collect : Bool) (i len : Nat) (S : List Std.U8 → Prop)
    (new : List (Std.U64 × Std.U64)) (wrong : Prop := True) : Prop where
  once : ∀ a b, S a → S b → a = b
  size : ∀ a, S a → a.length = len
  some_ : 0 < len
  short : new.length ≤ 1
  render : ∀ (record : Std.Usize) (w : Renderer (σ := σ) false false false) (out : Slice Std.U8), record.val = i → Ready c frags collect w →
    out.val.length = len → w.written.fdes.val.length < Std.Usize.max →
    ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = len ∧
      (∀ e, q = .Err e → (∃ x, e = .Failed x) ∧ wrong) ∧
      (q = .Ok () → Ready c frags collect w' ∧ S out'.val ∧ w'.written.fdes.val = w.written.fdes.val ++ new)

/-- With the bytes that `S` allows. If there are none, any will do, since `render` fails. -/
theorem Shows.gives {c : FragContext (σ := σ)} {frags : Slice bald_layout_script_types.Frag} {collect : Bool} {i len : Nat} {S : List Std.U8 → Prop}
    {new : List (Std.U64 × Std.U64)} {wrong : Prop} (h : Shows c frags collect i len S new wrong) {bytes : List Std.U8} (size : bytes.length = len)
    (mine : S bytes ∨ ∀ a, ¬S a) : Renders c frags collect i len bytes new True wrong := by
  refine ⟨size,h.short,fun record w out is ready length room => ?_⟩
  obtain ⟨q,w',out',run,len',bad,good⟩ := h.render record w out is ready length room
  refine ⟨q,w',out',run,len',bad,fun yes => ?_⟩
  obtain ⟨a,b,d⟩ := good yes
  refine ⟨a,?_,d,trivial⟩
  rcases mine with m | none_
  · exact h.once _ _ b m
  · exact absurd b (none_ _)

/-- **`write_run` leaves at each record's place bytes for which `S` holds**, and returns the rows of all records in order.
Bytes outside the records stay, or become zero with `clear`. Or it returns an error. -/
theorem written (linked : FrameRender.Linked σ) (c : FragContext (σ := σ)) (alone : c.recording = false) (frags : Slice bald_layout_script_types.Frag) (clear : Bool)
    (S : Nat → List Std.U8 → Prop) (new : Nat → List (Std.U64 × Std.U64)) {wrong : Nat → Prop}
    (shows_ : ∀ (i : Nat) f, frags.val[i]? = some f → Shows c frags (collects c) i f.len.val (S i) (new i) (wrong i))
    {size : Nat} (fits : FrameRuns.Fits size 0 (spans frags)) (base : Std.Usize) (out : Slice Std.U8)
    (start : ∀ (i : Nat) f, frags.val[i]? = some f → base.val ≤ f.out_off.val) (wide : base.val+out.val.length ≤ Std.Usize.max)
    (room : ∀ (i : Nat) f, frags.val[i]? = some f → f.out_off.val+f.len.val ≤ base.val+out.val.length) :
    ∃ r out', write_run (σ := σ) false clear false c frags 0#usize base out = ok (r,out') ∧ out'.val.length = out.val.length ∧
      (∀ e, r = .Err e → ∃ i f, frags.val[i]? = some f ∧ wrong i) ∧ ∀ w, r = .Ok w → w.fdes.val = rowsOf new frags.val.length ∧
        (∀ (i : Nat) f, frags.val[i]? = some f → S i ((out'.val.drop (f.out_off.val-base.val)).take f.len.val)) ∧
        ∀ k < out.val.length, (∀ f ∈ frags.val, ¬(f.out_off.val ≤ base.val+k ∧ base.val+k < f.out_off.val+f.len.val)) →
          out'.val[k]? = if clear then some 0#u8 else out.val[k]? := by
  classical
  -- Bytes for every record: those that `S` allows, or `b`.
  let pick (b : Std.U8) (i : Nat) : List Std.U8 := if h : ∃ a, S i a then h.choose else List.replicate ((frags.val[i]?.map (·.len.val)).getD 0) b
  have renders (b : Std.U8) : ∀ i f, frags.val[i]? = some f → Renders c frags (collects c) i f.len.val (pick b i) (new i) True (wrong i) := by
    intro i f h
    have s := shows_ i f h
    by_cases e : ∃ a, S i a
    · have is : pick b i = e.choose := dite_eq_left e
      exact s.gives (by rw [is]; exact s.size _ e.choose_spec) (.inl (by rw [is]; exact e.choose_spec))
    · have is : pick b i = List.replicate f.len.val b := by simp only [pick]; rw [dite_eq_right e,h]; rfl
      exact s.gives (by rw [is]; simp) (.inr fun a m => e ⟨a,m⟩)
  obtain ⟨r,out',run,len',far,done_⟩ := run_exact linked c alone frags clear (pick 0#u8) new (renders 0#u8) fits base out (fun f h => start 0 f h) wide room
  obtain ⟨r2,out2,run2,_,_,done2⟩ := run_exact linked c alone frags clear (pick 1#u8) new (renders 1#u8) fits base out (fun f h => start 0 f h) wide room
  rw [run] at run2
  obtain ⟨rfl,rfl⟩ : r = r2 ∧ out' = out2 := by simpa using run2
  refine ⟨r,out',run,len',far,fun w yes => ⟨(done_ w yes).1,fun i f h => ?_,fun k lt free => ?_⟩⟩
  rotate_left
  · refine (done_ w yes).2.other k (Nat.zero_le _) lt ?_
    rintro ⟨i,p,_,_,h,low,high⟩
    simp only [spans,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨f,h,rfl⟩ := h
    exact free f (List.mem_of_getElem? h) ⟨low,by simpa using high⟩
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have s := shows_ i f h
  have part (b : Std.U8) (left : FrameFill.Left (spans frags) (pick b) clear 0 frags.val.length base.val 0 out.val out'.val) (size : (pick b i).length = f.len.val) :
      (out'.val.drop (f.out_off.val-base.val)).take f.len.val = pick b i := by
    refine List.ext_getElem? fun t => ?_
    simp only [List.getElem?_take,List.getElem?_drop]
    split
    · rename_i less
      have := left.record i (f.out_off,core.convert.num.FromU64U32.from f.len) t (Nat.zero_le _) lt (by simp [spans,h]) (by simpa using less)
      have low := start i f h
      rw [show f.out_off.val-base.val+t = f.out_off.val+t-base.val by omega]
      exact this
    · rw [List.getElem?_eq_none (by omega)]
  have a := part 0#u8 (done_ w yes).2 (renders 0#u8 i f h).size
  have b := part 1#u8 (done2 w yes).2 (renders 1#u8 i f h).size
  by_cases e : ∃ a, S i a
  · have is : pick 0#u8 i = e.choose := dite_eq_left e
    rw [a,is]; exact e.choose_spec
  · -- No bytes would do, but the run left some.
    have p0 : pick 0#u8 i = List.replicate f.len.val 0#u8 := by simp only [pick]; rw [dite_eq_right e,h]; rfl
    have p1 : pick 1#u8 i = List.replicate f.len.val 1#u8 := by simp only [pick]; rw [dite_eq_right e,h]; rfl
    have := a.symm.trans b
    rw [p0,p1] at this
    have first := congrArg (·[0]?) this
    simp [s.some_] at first

/-- A CIE for `written`. -/
theorem cie_shows (linked : Stored σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag} {collect : Bool} {i : Nat}
    {frag : bald_layout_script_types.Frag} (at_ : frags.val[i]? = some frag) {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64}
    (here : Here false c frag s raw place) (kind : frag.kind = .Cie 0#u32) (some_ : 0 < frag.len.val) {what : Plan}
    (planned : ∀ record, Planned c record frag s raw place what) (alone : Alone s frag what) :
    Shows c frags collect i frag.len.val (Wrote s frag place what (fun _ => False) raw.val) [] := by
  have size : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  refine ⟨fun a b x y => List.ext_getElem? fun q => once x y q id,fun a x => x.length.trans size,some_,by simp,fun record w out is ready len _ => ?_⟩
  obtain ⟨q,w',out',run,len',bad,good⟩ := cie_written linked fixed (is ▸ at_) here kind (planned record) alone w out ready (len.trans size.symm)
  exact ⟨q,w',out',run,len'.trans size,fun e h => ⟨bad e h,trivial⟩,fun h => by obtain ⟨a,b,d⟩ := good h; exact ⟨a,b,by rw [d]; simp⟩⟩

/-- An FDE for `written`. -/
theorem fde_shows (linked : Stored σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag} {collect : Bool} {i : Nat}
    {frag : bald_layout_script_types.Frag} (at_ : frags.val[i]? = some frag) {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64}
    (here : Here false c frag s raw place) {cie : bald_layout_script_types.EhFrameFragmentId} {enc : Std.U8} (kind : frag.kind = .Fde cie enc)
    {g : bald_layout_script_types.Frag} (owner : c.layout.eh.frags.val[cie.val]? = some g) {what : Plan}
    (planned : ∀ record, Planned c record frag s raw place what) (alone : Alone s frag what)
    (behind : ∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → 8 ≤ at_.val)
    {cieAddr : Std.U64} (isCie : cieAddr.val = c.osec.addr.val+c.layout.eh.base.val+g.out_off.val) {back : Std.U32}
    (points : _root_.bald_output_eh_reloc.cie_pointer place cieAddr = ok (some back)) (room : place.val+8 < 2^64)
    {start : Std.U64} {size n : Nat} (bytes_ : SystemLink.Frames.pointerSize .x86 enc.val = some n) (long_ : 8+2*n ≤ frag.len.val)
    (reads : ∀ out, Described s frag place what back raw.val out →
      SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) enc.val 0 (place.val+8) = .ok start.val ∧
      SystemLink.Frames.extent (LinkBytes.bytes (out.drop 8)) enc.val 0 = .ok size) :
    Shows c frags collect i frag.len.val (Described s frag place what back raw.val) (row collect size start place) := by
  have full : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  refine ⟨fun a b x y => List.ext_getElem? fun q => ?_,fun a x => x.wrote.length.trans full,by omega,by unfold row; split <;> simp,fun record w out is ready len space => ?_⟩
  · by_cases h : 4 ≤ q ∧ q < 8
    · have := congrArg (·[q-4]?) (x.points.trans y.points.symm)
      simpa only [List.getElem?_take,List.getElem?_drop,show q-4 < 4 by omega,ite_true,show 4+(q-4) = q by omega] using this
    · exact once x.wrote y.wrote q h
  · obtain ⟨q,w',out',run,len',bad,good⟩ := fde_written linked fixed (is ▸ at_) here kind owner (planned record) alone behind isCie points room bytes_ (by omega) reads w out ready
      (len.trans full.symm) space
    exact ⟨q,w',out',run,len'.trans full,fun e h => ⟨bad e h,trivial⟩,good⟩

#print axioms once
#print axioms written
#print axioms cie_shows
#print axioms fde_shows
end FrameWrittenRun
