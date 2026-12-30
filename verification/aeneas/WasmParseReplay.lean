import WasmParseDecoded
import WasmParseLinking

/-! Bald reads the relocations of a file into short records, and again into long ones if an addend does not fit. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind)
open WasmLink.Parse (Listed part)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ]

abbrev Relocations := bald_wasm_object.object.relocations.Relocations
abbrev IterMut := core.slice.iter.IterMut

/-! ## No relocations again -/

/-- The body of a loop that changes each element of a slice. -/
def rewrite {T : Type} (f : T → T) : IterMut T × (IterMut T → IterMut T) → Result (ControlFlow (IterMut T × (IterMut T → IterMut T)) (IterMut T)) :=
  fun (iter,back) => do
    let (o,iter1,next_back) ← core.slice.iter.IteratorIterMut.next iter
    match o with
    | none => ok (.done (back (next_back iter1 none)))
    | some c => ok (.cont (iter1,fun im => back (next_back im (some (f c)))))

theorem rewritten {T : Type} (f : T → T) (s : Slice T) : ∀ (n i : Nat) (back : IterMut T → IterMut T), i + n = s.val.length →
    ∃ s' : Slice T, loop (rewrite f) (⟨s,i⟩,back) = ok (back ⟨s',s.val.length⟩) ∧ s'.val = s.val.take i ++ (s.val.drop i).map f := by
  intro n
  induction n with
  | zero =>
    intro i back left
    have over : ¬ i < s.len.val := by change ¬ i < s.val.length; omega
    refine ⟨s,?_,by rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega)]; simp⟩
    rw [loop.eq_def,show i = s.val.length by omega]
    have over : ¬ s.val.length < s.len.val := Nat.lt_irrefl _
    refine Straight.pass (x := ControlFlow.done _) ?_ _
    have next : core.slice.iter.IteratorIterMut.next (⟨s,s.val.length⟩ : IterMut T) = ok (none,⟨s,s.val.length⟩,fun it _ => it) := by
      simp only [core.slice.iter.IteratorIterMut.next,dite_eq_right over]
    exact Straight.pass next _
  | succ n ih =>
    intro i back left
    have lt : i < s.val.length := by omega
    obtain ⟨s',run,is⟩ := ih (i+1) (fun im => back { im with slice := im.slice.setAtNat i (f s.val[i]) }) (by omega)
    refine ⟨s'.setAtNat i (f s.val[i]),?_,?_⟩
    · rw [loop.eq_def]
      refine (Straight.pass (x := ControlFlow.cont (⟨s,i+1⟩,fun im => back { im with slice := im.slice.setAtNat i (f s.val[i]) })) ?_ _).trans run
      have next : core.slice.iter.IteratorIterMut.next (⟨s,i⟩ : IterMut T) = ok (some s.val[i],⟨s,i+1⟩,
          fun it x => match x with | none => it | some x => { it with slice := it.slice.setAtNat i x }) := by
        simp only [core.slice.iter.IteratorIterMut.next,dite_eq_left (show i < s.len.val from lt)]
        rfl
      exact Straight.pass next _
    · have : (s'.setAtNat i (f s.val[i])).val = s'.val.set i (f s.val[i]) := Slice.from_val _ _
      rw [this,is,List.set_append_left _ _ (by rw [List.length_take]; omega),List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some,
        List.set_append_right _ _ (by rw [List.length_take]; omega),List.length_take,Nat.min_eq_left (by omega),Nat.sub_self,List.set_cons_zero,
        List.append_assoc,List.singleton_append,List.drop_eq_getElem_cons lt,List.map_cons]

def blanked (c : Part) : Part := { c with relocs := { start := 0#usize, «end» := 0#usize } }
def blankedCustom (c : CustomPart) : CustomPart := { c with chunk := blanked c.chunk }

theorem forget_ok (s : Slice Part) : ∃ s', bald_wasm_input_relocs.input_relocs.forget s = ok s' ∧ s'.val = s.val.map blanked := by
  obtain ⟨s',run,is⟩ := rewritten blanked s s.val.length 0 (fun im => im) (by omega)
  refine ⟨s',?_,by simpa using is⟩
  have run : bald_wasm_input_relocs.input_relocs.forget_loop ⟨s,0⟩ (fun im => im) = ok ⟨s',s.val.length⟩ := by
    unfold bald_wasm_input_relocs.input_relocs.forget_loop
    refine (congrArg (fun g => loop g _) (funext fun ⟨it,back⟩ => ?_)).trans run
    refine congrArg (Bind.bind (core.slice.iter.IteratorIterMut.next it)) (funext fun x => ?_)
    obtain ⟨o,it,next_back⟩ := x
    cases o <;> rfl
  unfold bald_wasm_input_relocs.input_relocs.forget
  exact (Straight.pass rfl _).trans (Straight.pass run _)

/-! ## The relocations of a chunk -/

/-- A short record in full. -/
def wide (c : Compact) : Reloc := ⟨c.kind,UScalar.cast .Usize c.offset,c.index,core.convert.num.FromI64I32.from c.addend⟩

/-- Bald's records of a file in full. -/
def listed : Relocations → List Reloc
  | .Compact v => v.val.map wide
  | .Wide v => v.val

/-- Chunk `c'` is `c` with those of the relocations `ys` that lie in it, among the records `rel` of its file. -/
structure Given (rel : Relocations) (ys : List Fixup) (c c' : Part) : Prop where
  chunk : ∃ s, c' = { flagged ((ys.filter (placed c).item.holds).any (tabled ·.kind)) c with relocs := s }
  inside : Ending (listed rel).length c'.relocs
  records : List.Forall₂ Is (((listed rel).drop c'.relocs.start.val).take (c'.relocs.end.val-c'.relocs.start.val)) ((placed c).item.share ys)
  longest : Longest c ys

/-- **What `o` has of the relocations of a file**, whose lists for its sections are `lists`: the object `o0` was read without them. -/
structure Relocated (sections_ : Slice Std.U8) (o0 o : Object) (lists : List Listed) : Prop where
  same : o = { o0 with code := o.code, data := o.data, custom := o.custom, relocations := o.relocations, code_ref_funcs :=
      o0.code_ref_funcs || (part (isKind sections_ 10#u8) lists).any (refers_to (alloc.vec.Vec.deref o0.code) true), custom_type_relocs := o0.custom_type_relocs || (part (isKind sections_ 0#u8) lists).any (·.kind == 6) }
  code : List.Forall₂ (Given o.relocations (part (isKind sections_ 10#u8) lists)) o0.code.val o.code.val
  data : List.Forall₂ (Given o.relocations (part (isKind sections_ 11#u8) lists)) o0.data.val o.data.val
  custom : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧
    Given o.relocations (part (· == c.section.val) lists) c.chunk c'.chunk) o0.custom.val o.custom.val

theorem filled_short {v : alloc.vec.Vec Compact} {ys : List Fixup} {c c' : Part} (h : Filled Short v ys c c') : Given (.Compact v) ys c c' := by
  refine ⟨h.chunk,by simpa [listed] using h.ending,?_,h.longest⟩
  simp only [listed]
  rw [← List.map_drop,← List.map_take,List.forall₂_map_left_iff]
  refine h.entries.imp fun t f e => ?_
  obtain ⟨x,run,is⟩ := e.short
  have run' : bald_wasm_object.object.relocations.Compact.decode t = ok (wide t) := by simp [bald_wasm_object.object.relocations.Compact.decode,lift,wide]
  have : x = wide t := by simpa using run.symm.trans run'
  exact this ▸ is

theorem filled_long {v : alloc.vec.Vec Reloc} {ys : List Fixup} {c c' : Part} (h : Filled Parts v ys c c') : Given (.Wide v) ys c c' :=
  ⟨h.chunk,h.ending,h.entries.imp fun _ _ e => e.wide,h.longest⟩

/-! ## Once more -/

/-- Chunk `c'` is `c`, but for a mark that it has if a relocation of `ys` asks for it. -/
def Again (ys : List Fixup) (c c' : Part) : Prop :=
  ∃ yes, c' = { flagged yes c with relocs := { start := 0#usize, «end» := 0#usize } } ∧ (yes = true → ∃ f ∈ ys, (placed c).item.holds f = true ∧ tabled f.kind = true)

theorem Loose.again {ys : List Fixup} {c c' : Part} (h : Loose ys c c') : Again ys c (blanked c') := by
  obtain ⟨y,s,rfl,k⟩ := h
  exact ⟨y,rfl,k⟩

theorem Again.given {ys : List Fixup} {rel : Relocations} {c c1 c2 : Part} (h : Again ys c c1) (k : Given rel ys c1 c2) : Given rel ys c c2 := by
  obtain ⟨y,rfl,yes⟩ := h
  obtain ⟨⟨s,is⟩,a,b,w⟩ := k
  have place : placed { flagged y c with relocs := { start := 0#usize, «end» := 0#usize } } = placed c := flagged_place _ _ _
  unfold Longest at w
  rw [place] at is b w
  refine ⟨⟨s,?_⟩,a,b,w⟩
  rw [is,flagged_again]
  suffices (y || (ys.filter (placed c).item.holds).any (tabled ·.kind)) = (ys.filter (placed c).item.holds).any (tabled ·.kind) by rw [this]
  cases y with
  | false => rfl
  | true =>
    obtain ⟨f,mem,holds,mark⟩ := yes rfl
    exact (Bool.true_or _).trans (List.any_eq_true (p := fun f => tabled f.kind) |>.mpr ⟨f,List.mem_filter.mpr ⟨mem,holds⟩,mark⟩).symm

theorem forall₂_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {Q : α → γ → Prop} (h : ∀ a b c, R a b → S b c → Q a c) {l : List α} {l1 : List β}
    {l2 : List γ} (one : List.Forall₂ R l l1) (two : List.Forall₂ S l1 l2) : List.Forall₂ Q l l2 := by
  induction one generalizing l2 with
  | nil => cases two; exact .nil
  | cons a _ ih => cases two with | cons b two => exact .cons (h _ _ _ a b) (ih two)

theorem again_places {ys : List Fixup} {l l' : Slice Part} (h : List.Forall₂ (Again ys) l.val l'.val) : places l' = places l := by
  unfold places
  generalize l.val = a at h
  generalize l'.val = b at h
  induction h with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨y,rfl,-⟩ := one
    rw [List.map_cons,List.map_cons,ih,flagged_place]

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,by simp,one⟩
    · obtain ⟨a,m,r⟩ := ih b mem
      exact ⟨a,List.mem_cons_of_mem _ m,r⟩

theorem again_ready {ys : List Fixup} {l l' : Slice Part} (h : List.Forall₂ (Again ys) l.val l'.val) (ready : Ready l) : Ready l' := by
  refine ⟨⟨by rw [again_places h]; exact ready.laid.apart,fun c' mem => ?_⟩,fun c' mem => ?_⟩
  · obtain ⟨c,m,y,rfl,-⟩ := forall₂_right h c' mem
    rw [flagged_start,flagged_bytes]
    exact ready.laid.inside c m
  · obtain ⟨c,m,y,rfl,-⟩ := forall₂_right h c' mem
    exact Nat.lt_irrefl _

theorem again_refers {ys : List Fixup} {l l' : Slice Part} (h : List.Forall₂ (Again ys) l.val l'.val) (code : Bool) : refers_to l' code = refers_to l code := by
  funext f
  unfold refers_to
  rw [again_places h]
  generalize WasmLink.Parse.home (places l) f = i
  rw [List.forall₂_iff_get] at h
  obtain ⟨length,each_⟩ := h
  by_cases lt : i < l.val.length
  · obtain ⟨y,is,-⟩ := each_ i lt (by omega)
    simp only [List.get_eq_getElem] at is
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by omega),is]
    simp only [Option.any_some]
    rw [flagged_bytes,flagged_start]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem decoding_relocated {T : Type} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop} {rel : alloc.vec.Vec T → Relocations}
    (all_ : ∀ v ys c c', Filled means v ys c c' → Given (rel v) ys c c') {sections_ : Slice Std.U8} {o0 o1 : Object} {out : Decoded T} {lists : List Listed} {used : Nat}
    (h : Decoding means sections_ o0 o1 out lists used) :
    Relocated sections_ o0 { o1 with relocations := rel out.records, code_ref_funcs := o0.code_ref_funcs || out.code_ref_funcs, custom_type_relocs :=
      o0.custom_type_relocs || out.custom_type_relocs } lists := by
  refine ⟨?_,h.code.imp (all_ _ _),h.data.imp (all_ _ _),h.custom.imp fun _ _ f => ⟨f.1,all_ _ _ _ _ f.2⟩⟩
  rw [← h.refs,← h.types,h.same]

def put (from_ : Object) (relocations : Relocations) (code_ref_funcs custom_type_relocs : Bool) (x : Object) : Object :=
  { x with code := from_.code, data := from_.data, custom := from_.custom, relocations, code_ref_funcs, custom_type_relocs }

theorem given_all {rel : Relocations} {ys : List Fixup} {l l1 l2 : List Part} (a : List.Forall₂ (Again ys) l l1) (b : List.Forall₂ (Given rel ys) l1 l2) :
    List.Forall₂ (Given rel ys) l l2 := forall₂_trans (fun _ _ _ a b => a.given b) a b

theorem customs_given {rel : Relocations} {lists : List Listed} (c c1 c2 : CustomPart)
    (a : c1 = { c with chunk := c1.chunk } ∧ Again (part (· == c.section.val) lists) c.chunk c1.chunk)
    (b : c2 = { c1 with chunk := c2.chunk } ∧ Given rel (part (· == c1.section.val) lists) c1.chunk c2.chunk) :
    c2 = { c with chunk := c2.chunk } ∧ Given rel (part (· == c.section.val) lists) c.chunk c2.chunk := by
  have same : c1.section = c.section := by rw [a.1]
  refine ⟨b.1.trans (congrArg (fun x : CustomPart => { x with chunk := c2.chunk }) a.1),a.2.given (same ▸ b.2)⟩

/-- **Bald reads the relocations of a file as the Lean linker does**, or refuses the file. The payloads of its relocation sections are lists
that the Lean linker reads and accepts, for different sections. -/
theorem relocations_read {sections_ : Slice Std.U8} {o : Object} {kinds : List SymbolKind} (awaits : Awaits sections_ o kinds)
    (globals : ∀ c ∈ o.defined_globals.val, Blank c) (payloads : Slice (Slice Std.U8)) {all : List Listed} (nodup : (all.map (·.1)).Nodup)
    (pays : List.Forall₂ (Payload sections_) payloads.val all) (room : total payloads.val ≤ Std.Usize.max) :
    Changes (bald_wasm_input_relocs.input_relocs.read_relocations o sections_ payloads) fun _ o' => Relocated sections_ o o' all := by
  unfold bald_wasm_input_relocs.input_relocs.read_relocations
  obtain ⟨x,o1,run,⟨rfl,o2,out,used,h,rfl⟩ | ⟨e,rfl⟩ | ⟨rfl,halt⟩⟩ := decoded_all (inst := bald_wasm_object.object.relocations.Narrow.Insts.Bald_wasm_objectObjectRelocationsRepresentationCompact)
    (narrow_encodes _ _ _) (finish := .Compact) (fun _ => rfl) awaits payloads nodup pays room
  · exact ⟨_,_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (ite_eq_left rfl)),.inl ⟨_,rfl,decoding_relocated (rel := .Compact) (fun _ _ _ _ => filled_short) h⟩⟩
  · exact ⟨_,_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr ⟨_,rfl⟩⟩
  obtain ⟨back1,split1,is1⟩ := deref_mut_ok o1.code
  obtain ⟨back2,split2,is2⟩ := deref_mut_ok o1.data
  obtain ⟨back3,split3,is3⟩ := deref_mut_ok o1.defined_globals
  obtain ⟨s1,forget1,v1⟩ := forget_ok (alloc.vec.Vec.deref o1.code)
  obtain ⟨s2,forget2,v2⟩ := forget_ok (alloc.vec.Vec.deref o1.data)
  obtain ⟨s3,forget3,v3⟩ := forget_ok (alloc.vec.Vec.deref o1.defined_globals)
  obtain ⟨s4,forget4,v4⟩ := rewritten blankedCustom o1.custom.slice o1.custom.val.length 0 (fun im => im) (Nat.zero_add _)
  have code1 : List.Forall₂ (Again (part (isKind sections_ 10#u8) all)) o.code.val (back1 s1).val := by
    rw [← deref_val (back1 s1),is1,v1,deref_val,List.forall₂_map_right_iff]
    exact halt.code.imp fun _ _ => Loose.again
  have data1 : List.Forall₂ (Again (part (isKind sections_ 11#u8) all)) o.data.val (back2 s2).val := by
    rw [← deref_val (back2 s2),is2,v2,deref_val,List.forall₂_map_right_iff]
    exact halt.data.imp fun _ _ => Loose.again
  have custom1 : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧ Again (part (· == c.section.val) all) c.chunk c'.chunk)
      o.custom.val s4.val := by
    rw [v4,List.take_zero,List.nil_append,List.drop_zero]
    change List.Forall₂ _ _ (o1.custom.val.map blankedCustom)
    rw [List.forall₂_map_right_iff]
    exact halt.custom.imp fun c c' f => ⟨by obtain ⟨a,-⟩ := f; rw [a]; rfl,f.2.again⟩
  have globals1 : back3 s3 = o.defined_globals := by
    have from_ : o1.defined_globals = o.defined_globals := by rw [halt.same]
    have same : s3 = alloc.vec.Vec.deref o.defined_globals := by
      refine Slice.ext _ _ ?_
      rw [v3,deref_val,deref_val,from_]
      exact (List.map_congr_left fun c m => show blanked c = id c by unfold blanked; rw [← globals c m]; rfl).trans (List.map_id _)
    refine alloc.vec.Vec.ext _ _ ?_
    rw [← deref_val (back3 s3),is3,same,deref_val]
  have customs1 : bald_wasm_input_relocs.input_relocs.replay_loop ⟨o1.custom.slice,0⟩ (fun im => im) = ok ⟨s4,o1.custom.val.length⟩ := by
    unfold bald_wasm_input_relocs.input_relocs.replay_loop
    refine (congrArg (fun g => loop g _) (funext fun ⟨it,back⟩ => ?_)).trans forget4
    refine congrArg (Bind.bind (core.slice.iter.IteratorIterMut.next it)) (funext fun x => ?_)
    obtain ⟨o,it,next_back⟩ := x
    cases o <;> rfl
  let o3 : Object := { o1 with defined_globals := back3 s3, code := back1 s1, data := back2 s2, custom := ⟨s4⟩ }
  have same3 : o3 = { o with code := o3.code, data := o3.data, custom := o3.custom } := by
    change ({ o1 with defined_globals := back3 s3, code := back1 s1, data := back2 s2, custom := ⟨s4⟩ } : Object) = _
    rw [globals1,halt.same]
  have members := forall₂_right custom1
  have awaits3 : Awaits sections_ o3 kinds := by
    have lens1 := code1.length_eq
    have lens2 := data1.length_eq
    have lens3 := custom1.length_eq
    refine ⟨by rw [same3]; exact awaits.kinds_,again_ready (by rw [deref_val,deref_val]; exact code1) awaits.code,
      again_ready (by rw [deref_val,deref_val]; exact data1) awaits.data,fun c' mem s one => ?_,fun c' mem => ?_,?_,awaits.one,?_,⟨?_,?_,?_⟩,by rw [same3]; exact awaits.types⟩
    · obtain ⟨c,m,-,h⟩ := members c' mem
      exact again_ready (by rw [single_val,one]; exact .cons h .nil) (awaits.custom c m (single c.chunk) (single_val _))
    · obtain ⟨c,m,e,-⟩ := members c' mem
      rw [e]
      exact awaits.inside c m
    · have numbers : o3.custom.val.map (·.section) = o.custom.val.map (·.section) := by
        refine (List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (custom1.imp fun c c' h => ?_)))).symm
        rw [h.1]
      have := awaits.apart
      rw [← List.pairwise_map (f := fun c : CustomPart => c.section) (R := fun a b => a.val ≠ b.val),← numbers,List.pairwise_map] at this
      exact this
    · have := awaits.few
      have g : o3.defined_globals = o.defined_globals := globals1
      rw [g]
      change (back1 s1).val.length + (back2 s2).val.length + _ + s4.val.length ≤ _
      omega
    · intro c' mem
      obtain ⟨c,-,y,rfl,-⟩ := forall₂_right code1 c' mem
      rfl
    · intro c' mem
      obtain ⟨c,-,y,rfl,-⟩ := forall₂_right data1 c' mem
      rfl
    · intro c' mem
      obtain ⟨c,-,-,y,e,-⟩ := members c' mem
      rw [e]
      rfl
  refine Changes.as ?_ ((Straight.pass run _).trans ((Straight.pass rfl _).trans (ite_eq_right (by decide))))
  unfold bald_wasm_input_relocs.input_relocs.replay
  refine Changes.as ?_ (Straight.pass (x := alloc.vec.Vec.deref_mut o1.code) rfl _)
  rw [split1]
  refine Changes.as ?_ (Straight.pass forget1 _)
  refine Changes.as ?_ (Straight.pass (x := alloc.vec.Vec.deref_mut o1.data) rfl _)
  rw [split2]
  refine Changes.as ?_ (Straight.pass forget2 _)
  refine Changes.as ?_ (Straight.pass (x := alloc.vec.Vec.deref_mut o1.defined_globals) rfl _)
  rw [split3]
  refine Changes.as ?_ (Straight.pass forget3 _)
  refine Changes.as ?_ (Straight.pass rfl _)
  refine Changes.as ?_ (Straight.pass customs1 _)
  obtain ⟨x,o4,run,⟨rfl,o5,out,used,h,rfl⟩ | ⟨e,rfl⟩ | ⟨rfl,halt⟩⟩ := decoded_all (inst := bald_wasm_object.object.relocations.Wide.Insts.Bald_wasm_objectObjectRelocationsRepresentationReloc)
    (wide_encodes _ _ _) (finish := .Wide) (fun _ => rfl) awaits3 payloads nodup pays room
  · have done_ := decoding_relocated (rel := .Wide) (fun _ _ _ _ => filled_long) h
    refine Changes.as ?_ ((Straight.pass run _).trans ((Straight.pass rfl _).trans (by first | exact Straight.pass rfl _ | rfl)))
    refine ⟨_,_,rfl,.inl ⟨_,rfl,?_⟩⟩
    refine ⟨?_,given_all code1 done_.code,given_all data1 done_.data,forall₂_trans customs_given custom1 done_.custom⟩
    have here : List.Forall₂ (Again (part (isKind sections_ 10#u8) all)) (alloc.vec.Vec.deref o.code).val (alloc.vec.Vec.deref o3.code).val := by
      rw [deref_val,deref_val]; exact code1
    have marks : o3.code_ref_funcs = o.code_ref_funcs := by rw [same3]
    have types : o3.custom_type_relocs = o.custom_type_relocs := by rw [same3]
    refine done_.same.trans ((congrArg (fun x : Object => put o5 (.Wide out.records) _ _ x) same3).trans ?_)
    unfold put
    rw [marks,types,again_refers here]
  · exact ⟨_,_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr ⟨_,rfl⟩⟩
  · obtain ⟨-,-,-,-,no⟩ := halt.wide
    cases no

#print axioms relocations_read
end WasmParse
