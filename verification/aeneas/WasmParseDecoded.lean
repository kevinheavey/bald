import WasmParseCustoms
import WasmLinkParseLists

/-! All lists of relocations of a file, one after another. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind)
open WasmLink.Parse (Increasing Listed part part_add part_none)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- Section `t` has this kind. -/
def isKind (sections_ : Slice Std.U8) (n : Std.U8) (t : Nat) : Bool := decide (sections_.val[t]? = some n)

variable {T : Type}

/-- Chunk `c'` is `c` with those of the relocations `ys` that lie in it. -/
structure Filled (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (records : alloc.vec.Vec T) (ys : List Fixup) (c c' : Part) : Prop where
  chunk : ∃ s, c' = { flagged ((ys.filter (placed c).item.holds).any (tabled ·.kind)) c with relocs := s }
  entries : List.Forall₂ (Entry means) (records_of records c'.relocs) ((placed c).item.share ys)
  longest : Longest c ys
  ending : Ending records.val.length c'.relocs

theorem flagged_place (b : Bool) (c : Part) (s : Span) : placed { flagged b c with relocs := s } = placed c := by cases b <;> rfl

theorem flagged_same (b : Bool) (c : Part) (s : Span) : ({ flagged b c with relocs := s } : Part).bytes = c.bytes ∧
    ({ flagged b c with relocs := s } : Part).start = c.start := by cases b <;> exact ⟨rfl,rfl⟩

variable {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop} {records records' : alloc.vec.Vec T} {ys : List Fixup} {c c' c2 : Part}

theorem Filled.place (h : Filled means records ys c c') : placed c' = placed c := by
  obtain ⟨s,rfl⟩ := h.chunk
  exact flagged_place _ _ _

theorem Filled.more (h : Filled means records ys c c') (le : records.val <+: records'.val) : Filled means records' ys c c' := by
  obtain ⟨more,is⟩ := le
  have in_ := h.ending
  refine ⟨h.chunk,?_,h.longest,in_.1,?_⟩
  · suffices same : records_of records' c'.relocs = records_of records c'.relocs by rw [same]; exact h.entries
    unfold records_of
    unfold Ending at in_
    rw [← is,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have := in_.2
    rw [← is,List.length_append]
    omega

theorem Filled.empty (h : Filled means records [] c c') : (∃ s, c' = { c with relocs := s }) ∧ ¬ c'.relocs.start.val < c'.relocs.end.val := by
  refine ⟨h.chunk,fun some_ => ?_⟩
  have none_ := h.entries.length_eq
  have := h.ending.2
  simp [records_of,WasmLink.Parse.Item.share] at none_
  omega

/-- A chunk without relocations. -/
def Blank (c : Part) : Prop := c.relocs = { start := 0#usize, «end» := 0#usize }

theorem Filled.start (blank : Blank c) : Filled means records [] c c := by
  refine ⟨⟨c.relocs,rfl⟩,?_,by simp [Longest,WasmLink.Parse.Item.share],by rw [blank]; exact ⟨Nat.le_refl 0,Nat.zero_le _⟩⟩
  unfold records_of
  rw [blank]
  exact .nil

theorem Filled.then (h : Filled means records [] c c') (k : Filled means records' ys c' c2) : Filled means records' ys c c2 := by
  obtain ⟨⟨s,rfl⟩,-⟩ := h.empty
  obtain ⟨⟨s2,rfl⟩,b,w,d⟩ := k
  refine ⟨⟨s2,?_⟩,b,w,d⟩
  generalize e : ((ys.filter (placed c).item.holds).any (tabled ·.kind)) = yes
  have : ((ys.filter (placed { c with relocs := s }).item.holds).any (tabled ·.kind)) = yes := e
  rw [this]
  cases yes <;> rfl

/-- The chunks of a section with the relocations `ys`. -/
def AllFilled (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (records : alloc.vec.Vec T) (ys : List Fixup) (l l' : List Part) : Prop :=
  List.Forall₂ (Filled means records ys) l l'

theorem forall₂_places {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (length : l'.length = l.length)
    (h : ∀ (i : Nat) (a : α) (b : β), l[i]? = some a → l'[i]? = some b → R a b) : List.Forall₂ R l l' := by
  rw [List.forall₂_iff_get]
  exact ⟨length.symm,fun i h1 h2 => h i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)⟩

theorem AllFilled.places {l l' : Slice Part} (h : AllFilled means records ys l.val l'.val) : places l' = places l := by
  unfold WasmParse.places
  generalize l.val = a at h
  generalize l'.val = b at h
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons,List.map_cons,ih,one.place]

theorem AllFilled.deref {v v' : alloc.vec.Vec Part} (h : AllFilled means records ys v.val v'.val) :
    AllFilled means records ys (alloc.vec.Vec.deref v).val (alloc.vec.Vec.deref v').val := by rw [deref_val,deref_val]; exact h

theorem AllFilled.back {v v' : alloc.vec.Vec Part} (h : AllFilled means records ys (alloc.vec.Vec.deref v).val (alloc.vec.Vec.deref v').val) :
    AllFilled means records ys v.val v'.val := by rw [deref_val,deref_val] at h; exact h

theorem AllFilled.ready {l l' : Slice Part} (h : AllFilled means records [] l.val l'.val) (ready : Ready l) : Ready l' := by
  have some_ : ∀ c' ∈ l'.val, ∃ c ∈ l.val, Filled means records [] c c' := by
    generalize l.val = a at h
    generalize l'.val = b at h
    induction h with
    | nil => simp
    | cons one _ ih =>
      intro c' mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,by simp,one⟩
      · obtain ⟨c,m,h⟩ := ih c' mem
        exact ⟨c,List.mem_cons_of_mem _ m,h⟩
  refine ⟨⟨by rw [h.places]; exact ready.laid.apart,fun c' mem => ?_⟩,fun c' mem => ?_⟩
  · obtain ⟨c,m,h⟩ := some_ c' mem
    obtain ⟨⟨s,rfl⟩,-⟩ := h.empty
    exact ready.laid.inside c m
  · obtain ⟨c,m,h⟩ := some_ c' mem
    exact h.empty.2

/-- A `ref.func` is where it was. -/
theorem AllFilled.refers {l l' : Slice Part} (h : AllFilled means records ys l.val l'.val) (code : Bool) : refers_to l' code = refers_to l code := by
  funext f
  unfold refers_to
  rw [h.places]
  generalize WasmLink.Parse.home (WasmParse.places l) f = i
  unfold AllFilled at h
  rw [List.forall₂_iff_get] at h
  obtain ⟨length,each_⟩ := h
  by_cases lt : i < l.val.length
  · obtain ⟨s,is⟩ := (each_ i lt (by omega)).chunk
    simp only [List.get_eq_getElem] at is
    obtain ⟨a,b⟩ := flagged_same ((ys.filter (placed l.val[i]).item.holds).any (tabled ·.kind)) l.val[i] s
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by omega),is]
    simp only [Option.any_some]
    rw [a,b]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem AllFilled.held {number : Std.U8} {l l1 l2 : Slice Part} {out out' : Decoded T} {n : Nat}
    (h : AllFilled means records [] l.val l1.val) (k : ListHeld means number l1 out ys l2 out' n) (same : out.records = records) : AllFilled means out'.records ys l.val l2.val := by
  have len := congrArg List.length h.places
  have len2 := congrArg List.length k.places_
  simp only [WasmParse.places,List.length_map] at len len2
  refine forall₂_places (by omega) fun i c c2 at_ at2 => ?_
  have lt : i < l1.val.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  have at1 := List.getElem?_eq_getElem lt
  obtain ⟨a,b,w,d⟩ := k.each_ i _ _ at1 at2
  have h := (List.forall₂_iff_get.mp h).2 i (by omega) lt
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp at_).2] at h
  exact h.then ⟨a,b,w,d (same ▸ h.ending)⟩

def single (c : Part) : Slice Part := .from [c] (by simp; scalar_tac)

theorem single_val (c : Part) : (single c).val = [c] := Slice.from_val _ _

theorem forall₂_self {α : Type} {R : α → α → Prop} (l : List α) (h : ∀ a ∈ l, R a a) : List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a (by simp)) (ih fun b m => h b (List.mem_cons_of_mem _ m))

theorem forall₂_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (k : ∀ a ∈ l, ∀ b, R a b → S a b) :
    List.Forall₂ S l l' := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (k _ (by simp) _ one) (ih fun a m => k a (List.mem_cons_of_mem _ m))

/-- What `decode_relocations` holds of the object `o0` after the lists `lists`, which take `used` bytes. -/
structure Decoding (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (sections_ : Slice Std.U8) (o0 o : Object) (out : Decoded T)
    (lists : List Listed) (used : Nat) : Prop where
  same : o = { o0 with code := o.code, data := o.data, custom := o.custom }
  code : AllFilled means out.records (part (isKind sections_ 10#u8) lists) o0.code.val o.code.val
  data : AllFilled means out.records (part (isKind sections_ 11#u8) lists) o0.data.val o.data.val
  custom : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧
    Filled means out.records (part (· == c.section.val) lists) c.chunk c'.chunk) o0.custom.val o.custom.val
  runs : out.extra_runs.val = []
  quiet : out.overlap = false
  count : out.records.val.length ≤ used
  refs : out.code_ref_funcs = (part (isKind sections_ 10#u8) lists).any (refers_to (alloc.vec.Vec.deref o0.code) true)
  types : out.custom_type_relocs = (part (isKind sections_ 0#u8) lists).any (·.kind == 6)

/-- Chunk `c'` is `c`, but for its records and a mark that it has if a relocation of `ys` asks for it. -/
def Loose (ys : List Fixup) (c c' : Part) : Prop :=
  ∃ yes s, c' = { flagged yes c with relocs := s } ∧ (yes = true → ∃ f ∈ ys, (placed c).item.holds f = true ∧ tabled f.kind = true)

theorem Filled.loose {ys' : List Fixup} (h : Filled means records ys c c') (sub : ys ⊆ ys') : Loose ys' c c' := by
  obtain ⟨s,is⟩ := h.chunk
  refine ⟨_,s,is,fun yes => ?_⟩
  obtain ⟨f,mem,mark⟩ := List.any_eq_true.mp yes
  obtain ⟨mem,holds⟩ := List.mem_filter.mp mem
  exact ⟨f,sub mem,holds,mark⟩

theorem AllFilled.loose {ys' : List Fixup} {l l' : List Part} (h : AllFilled means records ys l l') (sub : ys ⊆ ys') : List.Forall₂ (Loose ys') l l' :=
  h.imp fun _ _ h => h.loose sub

theorem AllFilled.marked {l l1 l2 : Slice Part} {ws : List Fixup} (h : AllFilled means records [] l.val l1.val) (k : Marked l1 ws l2) (sub : ws ⊆ ys) :
    List.Forall₂ (Loose ys) l.val l2.val := by
  have len := congrArg List.length h.places
  have len2 := congrArg List.length k.same
  simp only [WasmParse.places,List.length_map] at len len2
  refine forall₂_places (by omega) fun i c c2 at_ at2 => ?_
  have lt : i < l1.val.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  obtain ⟨s2,is⟩ := k.part i _ _ at2 (List.getElem?_eq_getElem lt)
  have f := (List.forall₂_iff_get.mp h).2 i (by omega) lt
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp at_).2] at f
  obtain ⟨⟨s,e⟩,-⟩ := f.empty
  rw [e] at is
  refine ⟨_,s2,is.trans (flagged_again _ false c s s2),fun yes => ?_⟩
  rw [Bool.false_or] at yes
  obtain ⟨g,mem,both⟩ := List.any_eq_true.mp yes
  obtain ⟨here,mark⟩ := Bool.and_eq_true_iff.mp both
  rw [h.places] at here
  have here : WasmLink.Parse.home (WasmParse.places l) g = i := beq_iff_eq.mp here
  refine ⟨g,sub mem,?_,mark⟩
  unfold WasmLink.Parse.home at here
  have small : i < (WasmParse.places l).length := by simp only [WasmParse.places,List.length_map]; omega
  have := List.findIdx_getElem (w := here ▸ small)
  simp only [here] at this
  simpa [WasmParse.places,(List.getElem?_eq_some_iff.mp at_).2] using this

/-- What `decode_relocations` leaves of `o0` if an addend in the lists `lists` does not fit its records. -/
structure Halted (fits : Int → Bool) (sections_ : Slice Std.U8) (o0 o : Object) (lists : List Listed) : Prop where
  same : o = { o0 with code := o.code, data := o.data, custom := o.custom }
  wide : ∃ l ∈ lists, ∃ f ∈ l.2, fits f.addend = false
  code : List.Forall₂ (Loose (part (isKind sections_ 10#u8) lists)) o0.code.val o.code.val
  data : List.Forall₂ (Loose (part (isKind sections_ 11#u8) lists)) o0.data.val o.data.val
  custom : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧
    Loose (part (· == c.section.val) lists) c.chunk c'.chunk) o0.custom.val o.custom.val

/-- `b` is the payload of a relocation section that the Lean linker reads as the list `l`. -/
structure Payload (sections_ : Slice Std.U8) (b : Slice Std.U8) (l : Listed) : Prop where
  read : ∃ p ys, Codec.u32.get (bytes b.val) 0 = .ok (l.1,p) ∧ WasmLink.vec WasmLink.relocEntry (bytes b.val) p = .ok (ys,(bytes b.val).size) ∧ ys.toList = l.2
  up : Increasing l.2
  clear : Clear l.2
  kind : isKind sections_ 10#u8 l.1 = true ∨ isKind sections_ 11#u8 l.1 = true ∨ isKind sections_ 0#u8 l.1 = true

/-- The object before its relocations, with one code section and one data section at most. -/
structure Awaits (sections_ : Slice Std.U8) (o : Object) (kinds : List SymbolKind) : Prop where
  kinds_ : Kinds (alloc.vec.Vec.deref o.symbols) kinds
  code : Ready (alloc.vec.Vec.deref o.code)
  data : Ready (alloc.vec.Vec.deref o.data)
  custom : ∀ c ∈ o.custom.val, ∀ s : Slice Part, s.val = [c.chunk] → Ready s
  inside : ∀ c ∈ o.custom.val, sections_.val[c.section.val]? = some 0#u8
  apart : o.custom.val.Pairwise fun a b => a.section.val ≠ b.section.val
  one : ∀ n, n = 10#u8 ∨ n = 11#u8 → ∀ t t', isKind sections_ n t = true → isKind sections_ n t' = true → t = t'
  few : o.code.val.length + o.data.val.length + o.defined_globals.val.length + o.custom.val.length ≤ Std.Usize.max
  blank : (∀ c ∈ o.code.val, Blank c) ∧ (∀ c ∈ o.data.val, Blank c) ∧ ∀ c ∈ o.custom.val, Blank c.chunk
  types : ∃ n, bald_wasm_types.types.InputTypes.len o.type_info = ok n

/-- Which sections have had a list. -/
def SeenAt (sections_ : Slice Std.U8) (seen : Slice Bool) (lists : List Listed) : Prop :=
  seen.val.length = sections_.val.length ∧ ∀ t < sections_.val.length, seen.val[t]? = some (decide (t ∈ lists.map (·.1)))

theorem SeenAt.add {sections_ : Slice Std.U8} {seen seen' : Slice Bool} {lists : List Listed} {l : Listed} (h : SeenAt sections_ seen lists)
    (is : seen'.val = seen.val.set l.1 true) : SeenAt sections_ seen' (lists ++ [l]) := by
  obtain ⟨a,b⟩ := h
  refine ⟨by rw [is,List.length_set,a],fun t lt => ?_⟩
  rw [is,List.getElem?_set]
  by_cases e : l.1 = t
  · simp [e,a,lt]
  · rw [ite_eq_right e,b t lt]
    simp [Ne.symm e]

theorem kinds_apart {sections_ : Slice Std.U8} {n m : Std.U8} {t : Nat} (h : isKind sections_ n t = true) (ne : n ≠ m) : isKind sections_ m t = false := by
  unfold isKind at *
  rw [of_decide_eq_true h]
  simpa using ne

theorem filled_more {l l' : List Part} (h : AllFilled means records ys l l') (le : records.val <+: records'.val) : AllFilled means records' ys l l' :=
  h.imp fun _ _ h => h.more le

theorem not_code (l : Slice Part) : refers_to l false = fun _ => false := by
  funext f
  unfold refers_to refers
  cases l.val[WasmLink.Parse.home (WasmParse.places l) f]? <;> rfl

/-- What one more list does to everything but the chunks. -/
theorem decoding_rest {sections_ : Slice Std.U8} {o0 o o' : Object} {out out' : Decoded T} {lists : List Listed} {used size t : Nat} {n : Std.U8} {l l' : Slice Part}
    (h : Decoding means sections_ o0 o out lists used) (k : ListHeld means n l { out with overlap := out.overlap || false } ys l' out' size) (clear : Clear ys)
    (sect : isKind sections_ n t = true) (which : n = 10#u8 ∧ l = alloc.vec.Vec.deref o.code ∨ n = 11#u8 ∨ n = 0#u8)
    (same : o' = { o0 with code := o'.code, data := o'.data, custom := o'.custom })
    (code : AllFilled means out'.records (part (isKind sections_ 10#u8) (lists ++ [(t,ys)])) o0.code.val o'.code.val)
    (data : AllFilled means out'.records (part (isKind sections_ 11#u8) (lists ++ [(t,ys)])) o0.data.val o'.data.val)
    (custom : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧
      Filled means out'.records (part (· == c.section.val) (lists ++ [(t,ys)])) c.chunk c'.chunk) o0.custom.val o'.custom.val) :
    Decoding means sections_ o0 o' out' (lists ++ [(t,ys)]) (used + size) := by
  have runs : out'.extra_runs = out.extra_runs := k.runs
  have count : out'.records.val.length = out.records.val.length + ys.length := k.count
  have refs : out'.code_ref_funcs = (out.code_ref_funcs || ys.any (refers_to l (n = 10#u8))) := k.refs
  have types : out'.custom_type_relocs = (out.custom_type_relocs || (n = 0#u8 && ys.any (·.kind == 6))) := k.types
  have := k.few
  have := h.count
  refine ⟨same,code,data,custom,by rw [runs]; exact h.runs,k.quiet (by simp [h.quiet]) clear,by omega,?_,?_⟩
  · rw [refs,part_add,List.any_append,h.refs]
    rcases which with ⟨rfl,rfl⟩ | rfl | rfl
    · simp only [sect,ite_true,decide_true]
      rw [h.code.deref.refers]
    · simp [kinds_apart sect (show (11#u8 : Std.U8) ≠ 10#u8 by decide),not_code]
    · simp [kinds_apart sect (show (0#u8 : Std.U8) ≠ 10#u8 by decide),not_code]
  · rw [types,part_add,List.any_append,h.types]
    rcases which with ⟨rfl,rfl⟩ | rfl | rfl
    · simp [kinds_apart sect (show (10#u8 : Std.U8) ≠ 0#u8 by decide)]
    · simp [kinds_apart sect (show (11#u8 : Std.U8) ≠ 0#u8 by decide)]
    · simp [sect]

/-- One more list. -/
theorem decoding_step {R : Type} {inst : bald_wasm_object.object.relocations.Representation R T} {fits : Int → Bool} (encodes : Encodes inst fits means)
    {sections_ b : Slice Std.U8} {customs : Slice (Option Std.Usize)} {seen : Slice Bool} {o0 o : Object} {out : Decoded T} {kinds : List SymbolKind}
    {lists : List Listed} {l : Listed} {used : Nat} (awaits : Awaits sections_ o0 kinds)
    (at_ : CustomsAt o0.custom.val sections_.val.length o0.custom.val.length customs.val) (payload : Payload sections_ b l)
    (new : l.1 ∉ lists.map (·.1)) (marks : SeenAt sections_ seen lists) (h : Decoding means sections_ o0 o out lists used)
    (room : used + b.val.length ≤ Std.Usize.max) :
    Ends (bald_wasm_input_relocs.input_relocs.decode_list inst o sections_ customs b seen out) (fun o' seen' out' =>
      SeenAt sections_ seen' (lists ++ [l]) ∧ Decoding means sections_ o0 o' out' (lists ++ [l]) (used + b.val.length))
      fun o' => Halted fits sections_ o0 o' (lists ++ [l]) := by
  obtain ⟨t,fs⟩ := l
  obtain ⟨p,ys,h1,h2,ys_⟩ := payload.read
  simp only at h1 ys_ new
  subst ys_
  have two : ∃ n, sections_.val[t]? = some n ∧ (n = 10#u8 ∨ n = 11#u8 ∨ n = 0#u8) := by
    rcases payload.kind with k | k | k
    · exact ⟨_,of_decide_eq_true k,.inl rfl⟩
    · exact ⟨_,of_decide_eq_true k,.inr (.inl rfl)⟩
    · exact ⟨_,of_decide_eq_true k,.inr (.inr rfl)⟩
  obtain ⟨n,sect,which⟩ := two
  have is_n : isKind sections_ n t = true := decide_eq_true sect
  have lt : t < sections_.val.length := (List.getElem?_eq_some_iff.mp sect).1
  have unseen : seen.val[t]? = some false := by rw [marks.2 t lt,decide_eq_false new]
  have before (hn : n = 10#u8 ∨ n = 11#u8) : part (isKind sections_ n) lists = [] := part_none fun l mem => by
    cases e : isKind sections_ n l.1 with
    | false => rfl
    | true => exact absurd (List.mem_map_of_mem mem) (awaits.one n hn _ _ e is_n ▸ new)
  have before' : part (· == t) lists = [] := part_none fun l mem => by
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    exact new (List.mem_map_of_mem mem)
  have lens1 : o.code.val.length = o0.code.val.length := h.code.length_eq.symm
  have lens2 : o.data.val.length = o0.data.val.length := h.data.length_eq.symm
  have lens3 : o.custom.val.length = o0.custom.val.length := h.custom.length_eq.symm
  have defined : o.defined_globals = o0.defined_globals := by rw [h.same]
  have symbols : o.symbols = o0.symbols := by rw [h.same]
  have info : o.type_info = o0.type_info := by rw [h.same]
  obtain ⟨types,types_⟩ := awaits.types
  have few := awaits.few
  have count := h.count
  have customs_ (hn : n = 0#u8) : ∃ found, customs.val[t]? = some found ∧ ∀ i, found = some i → ∃ c, o.custom.val[i.val]? = some c ∧ ∀ s : Slice Part, s.val = [c.chunk] → Ready s := by
    refine ⟨_,List.getElem?_eq_getElem (by rw [at_.length]; exact lt),fun i e => ?_⟩
    obtain ⟨il,c0,a0,e0⟩ := at_.none_else t i (by rw [List.getElem?_eq_getElem (by rw [at_.length]; exact lt),e])
    have il' : i.val < o.custom.val.length := by omega
    refine ⟨_,List.getElem?_eq_getElem il',fun s one => ?_⟩
    have f := ((List.forall₂_iff_get.mp h.custom).2 i.val (by omega) il').2
    simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp a0).2,e0,before'] at f
    exact AllFilled.ready (l := single c0.chunk) (by rw [one,single_val]; exact .cons f .nil) (awaits.custom c0 (List.mem_of_getElem? a0) _ (single_val _))
  obtain ⟨x,o',seen',out',run,⟨rfl,marked,good⟩ | bad | ⟨rfl,halt⟩⟩ := list_meet encodes (o := o) (kinds := kinds) (by rw [symbols]; exact awaits.kinds_) h1 h2 payload.up sect unseen
    (fun hn => AllFilled.ready (l := alloc.vec.Vec.deref o0.code) (by subst hn; have := h.code; rw [before (.inl rfl)] at this; exact this.deref) awaits.code)
    (fun hn => AllFilled.ready (l := alloc.vec.Vec.deref o0.data) (by subst hn; have := h.data; rw [before (.inr rfl)] at this; exact this.deref) awaits.data)
    customs_ which (types := types) (by rw [info]; exact types_) (by rw [lens1,lens2,lens3,defined]; exact few) (out := out) (by omega) (by rw [h.runs]; simp)
  rotate_left
  · exact ⟨_,_,_,_,run,.inr (.inl bad)⟩
  · refine ⟨_,_,_,_,run,.inr (.inr ⟨rfl,?_⟩)⟩
    have wide {P : List Fixup → Prop} (h : ∃ ws, ws <+: ys.toList ∧ (∃ f ∈ ws, fits f.addend = false) ∧ P ws) : ∃ l ∈ lists ++ [(t,ys.toList)], ∃ f ∈ l.2, fits f.addend = false := by
      obtain ⟨ws,le,⟨f,mem,no⟩,-⟩ := h
      exact ⟨(t,ys.toList),by simp,f,le.subset mem,no⟩
    have old (p : Nat → Bool) : part p lists ⊆ part p (lists ++ [(t,ys.toList)]) := by rw [part_add]; exact List.subset_append_left _ _
    have mine (p : Nat → Bool) (yes : p t = true) : ys.toList ⊆ part p (lists ++ [(t,ys.toList)]) := by
      rw [part_add]
      simp only [yes,ite_true]
      exact List.subset_append_right _ _
    have code_ := h.code.loose (old _)
    have data_ := h.data.loose (old _)
    have custom_ := h.custom.imp fun _ _ f => And.intro f.1 (f.2.loose (old _))
    rcases halt with ⟨rfl,v,rfl,k⟩ | ⟨rfl,v,rfl,k⟩ | ⟨rfl,i,c,c',v,one,one',a1,a2,rfl,iv,v1,v2,k⟩
    · refine ⟨congrArg (fun x : Object => { x with code := v }) h.same,wide k,?_,data_,custom_⟩
      obtain ⟨ws,le,-,k⟩ := k
      have := h.code
      rw [before (.inl rfl)] at this
      have := this.deref.marked k (fun _ m => mine _ is_n (le.subset m))
      rwa [deref_val,deref_val] at this
    · refine ⟨congrArg (fun x : Object => { x with data := v }) h.same,wide k,code_,?_,custom_⟩
      obtain ⟨ws,le,-,k⟩ := k
      have := h.data
      rw [before (.inr rfl)] at this
      have := this.deref.marked k (fun _ m => mine _ is_n (le.subset m))
      rwa [deref_val,deref_val] at this
    · refine ⟨congrArg (fun x : Object => { x with custom := v }) h.same,wide k,code_,data_,?_⟩
      obtain ⟨ws,le,-,k⟩ := k
      obtain ⟨il,ci,b1,b2⟩ := at_.none_else t i a1
      rw [iv]
      refine forall₂_places (by rw [List.length_set]; exact lens3) fun j c0 d e1 e2 => ?_
      have jl : j < o0.custom.val.length := (List.getElem?_eq_some_iff.mp e1).1
      have f := (List.forall₂_iff_get.mp h.custom).2 j jl (by omega)
      have g := (List.forall₂_iff_get.mp custom_).2 j jl (by omega)
      simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp e1).2] at f g
      by_cases ij : i.val = j
      · subst ij
        cases b1.symm.trans e1
        rw [List.getElem?_set_self (by omega)] at e2
        cases e2
        simp only [(List.getElem?_eq_some_iff.mp a2).2,b2,before'] at f
        obtain ⟨f1,f2⟩ := f
        refine ⟨by rw [f1],?_⟩
        have := AllFilled.marked (l := single ci.chunk) (l1 := one) (by rw [v1,single_val]; exact .cons f2 .nil) k
          (fun _ m => mine (· == ci.section.val) (by simp [b2]) (le.subset m))
        rw [v2,single_val] at this
        cases this with
        | cons h _ => exact h
      · rw [List.getElem?_set_ne ij] at e2
        rw [(List.getElem?_eq_some_iff.mp e2).2] at g
        exact g
  refine ⟨_,_,_,_,run,.inl ⟨rfl,marks.add marked,?_⟩⟩
  have full : (bytes b.val).size = b.val.length := bytes_size _
  rw [← full]
  have away (hn : n ≠ 0#u8) (le : out.records.val <+: out'.records.val) : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧
      Filled means out'.records (part (· == c.section.val) (lists ++ [(t,ys.toList)])) c.chunk c'.chunk) o0.custom.val o.custom.val := by
    refine forall₂_mem h.custom fun c mem c' f => ⟨f.1,?_⟩
    rw [part_add]
    have ne : t ≠ c.section.val := by
      rintro rfl
      have := awaits.inside c mem
      rw [sect] at this
      exact hn (Option.some.inj this)
    simp only [show (t == c.section.val) = false by simp [ne],Bool.false_eq_true,ite_false,List.append_nil]
    exact f.2.more le
  rcases good with (⟨rfl,v,rfl,k⟩ | ⟨rfl,v,rfl,k⟩ | ⟨rfl,i,c,c',v,one,one',a1,a2,rfl,iv,v1,v2,k⟩) | ⟨rfl,-,none_,rfl,rfl⟩
  · refine decoding_rest h k payload.clear is_n (.inl ⟨rfl,rfl⟩) (congrArg (fun x : Object => { x with code := v }) h.same) ?_ ?_ (away (by decide) k.records)
    · rw [part_add,before (.inl rfl)]
      simp only [is_n,ite_true,List.nil_append]
      have := h.code
      rw [before (.inl rfl)] at this
      exact (this.deref.held k rfl).back
    · rw [part_add]
      simp only [kinds_apart is_n (show (10#u8 : Std.U8) ≠ 11#u8 by decide),Bool.false_eq_true,ite_false,List.append_nil]
      exact filled_more h.data k.records
  · refine decoding_rest h k payload.clear is_n (.inr (.inl rfl)) (congrArg (fun x : Object => { x with data := v }) h.same) ?_ ?_ (away (by decide) k.records)
    · rw [part_add]
      simp only [kinds_apart is_n (show (11#u8 : Std.U8) ≠ 10#u8 by decide),Bool.false_eq_true,ite_false,List.append_nil]
      exact filled_more h.code k.records
    · rw [part_add,before (.inr rfl)]
      simp only [is_n,ite_true,List.nil_append]
      have := h.data
      rw [before (.inr rfl)] at this
      exact (this.deref.held k rfl).back
  · refine decoding_rest h k payload.clear is_n (.inr (.inr rfl)) (congrArg (fun x : Object => { x with custom := v }) h.same) ?_ ?_ ?_
    · rw [part_add]
      simp only [kinds_apart is_n (show (0#u8 : Std.U8) ≠ 10#u8 by decide),Bool.false_eq_true,ite_false,List.append_nil]
      exact filled_more h.code k.records
    · rw [part_add]
      simp only [kinds_apart is_n (show (0#u8 : Std.U8) ≠ 11#u8 by decide),Bool.false_eq_true,ite_false,List.append_nil]
      exact filled_more h.data k.records
    · obtain ⟨il,ci,b1,b2⟩ := at_.none_else t i a1
      rw [iv]
      refine forall₂_places (by rw [List.length_set]; exact lens3) fun j c0 d e1 e2 => ?_
      have jl : j < o0.custom.val.length := (List.getElem?_eq_some_iff.mp e1).1
      have f := (List.forall₂_iff_get.mp h.custom).2 j jl (by omega)
      simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp e1).2] at f
      by_cases ij : i.val = j
      · subst ij
        cases b1.symm.trans e1
        rw [List.getElem?_set_self (by omega)] at e2
        cases e2
        simp only [(List.getElem?_eq_some_iff.mp a2).2,b2,before'] at f
        obtain ⟨f1,f2⟩ := f
        refine ⟨by rw [f1],?_⟩
        have := AllFilled.held (l := single ci.chunk) (l1 := one) (by rw [v1,single_val]; exact .cons f2 .nil) k rfl
        rw [v2,single_val] at this
        rw [part_add,b2,before']
        simp only [beq_self_eq_true,ite_true,List.nil_append]
        cases this with
        | cons h _ => exact h
      · rw [List.getElem?_set_ne ij] at e2
        rw [(List.getElem?_eq_some_iff.mp e2).2] at f
        have ne : t ≠ c0.section.val := by
          rintro rfl
          obtain ⟨m,mv,at2⟩ := at_.has j c0 jl e1
          rw [a1] at at2
          cases at2
          exact ij mv
        refine ⟨f.1,?_⟩
        rw [part_add]
        simp only [show (t == c0.section.val) = false by simpa using ne,Bool.false_eq_true,ite_false,List.append_nil]
        exact f.2.more k.records
  · have more (p : Nat → Bool) : part p (lists ++ [(t,ys.toList)]) = part p lists := by rw [part_add,none_]; simp
    refine ⟨h.same,?_,?_,?_,h.runs,by simp [h.quiet],by simp only; omega,?_,?_⟩
    · rw [more]; exact h.code
    · rw [more]; exact h.data
    · simp only [more]; exact h.custom
    · rw [more]; exact h.refs
    · rw [more]; exact h.types

/-! ## All of them -/

/-- The bytes of the lists. -/
def total (payloads : List (Slice Std.U8)) : Nat := (payloads.map (·.val.length)).sum

/-- What `decode_relocations` returns: all relocations, a refusal, or an object that needs wide records. -/
def Settles (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (fits : Int → Bool) (finish : alloc.vec.Vec T → bald_wasm_object.object.relocations.Relocations)
    (sections_ : Slice Std.U8) (o0 : Object) (lists : List Listed) (run : Result (Answer Bool × Object)) : Prop :=
  ∃ x o, run = ok (x,o) ∧ ((x = .Ok true ∧ ∃ o1 out used, Decoding means sections_ o0 o1 out lists used ∧
      o = { o1 with relocations := finish out.records, code_ref_funcs := o0.code_ref_funcs || out.code_ref_funcs,
                    custom_type_relocs := o0.custom_type_relocs || out.custom_type_relocs }) ∨
    (∃ e, x = .Err e) ∨ (x = .Ok false ∧ Halted fits sections_ o0 o lists))

theorem part_sub (p : Nat → Bool) {l l' : List Listed} (h : l ⊆ l') : part p l ⊆ part p l' := by
  intro f mem
  unfold part at *
  obtain ⟨a,m,k⟩ := List.mem_flatMap.mp mem
  obtain ⟨m,y⟩ := List.mem_filter.mp m
  exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨h m,y⟩,k⟩

theorem Loose.more {ys' : List Fixup} (sub : ys ⊆ ys') (h : Loose ys c c') : Loose ys' c c' := by
  obtain ⟨y,s,is,k⟩ := h
  exact ⟨y,s,is,fun e => let ⟨f,m,r⟩ := k e; ⟨f,sub m,r⟩⟩

theorem Halted.more {fits : Int → Bool} {sections_ : Slice Std.U8} {o0 o : Object} {l l' : List Listed} (sub : l ⊆ l') (h : Halted fits sections_ o0 o l) :
    Halted fits sections_ o0 o l' :=
  ⟨h.same,let ⟨a,m,k⟩ := h.wide; ⟨a,sub m,k⟩,h.code.imp fun _ _ => Loose.more (part_sub _ sub),h.data.imp fun _ _ => Loose.more (part_sub _ sub),
    h.custom.imp fun _ _ f => ⟨f.1,f.2.more (part_sub _ sub)⟩⟩

theorem decoding_all {R : Type} {inst : bald_wasm_object.object.relocations.Representation R T} {fits : Int → Bool} (encodes : Encodes inst fits means)
    {finish : alloc.vec.Vec T → bald_wasm_object.object.relocations.Relocations} (finish_ : ∀ v, inst.finish v = ok (finish v))
    {sections_ : Slice Std.U8} {customs : alloc.vec.Vec (Option Std.Usize)} {o0 : Object} {kinds : List SymbolKind} (awaits : Awaits sections_ o0 kinds)
    (at_ : CustomsAt o0.custom.val sections_.val.length o0.custom.val.length customs.val) (payloads : Slice (Slice Std.U8))
    {all : List Listed} (nodup : (all.map (·.1)).Nodup) :
    ∀ (rest : List Listed) (i : Nat) (lists : List Listed) (o : Object) (out : Decoded T) (seen : alloc.vec.Vec Bool) (used : Nat), lists ++ rest = all →
      List.Forall₂ (Payload sections_) (payloads.val.drop i) rest → SeenAt sections_ (alloc.vec.Vec.deref seen) lists → Decoding means sections_ o0 o out lists used →
      used + total (payloads.val.drop i) ≤ Std.Usize.max →
      Settles means fits finish sections_ o0 all (bald_wasm_input_relocs.input_relocs.decode_relocations_loop inst o sections_ customs out seen ⟨payloads,i⟩) := by
  intro rest
  induction rest with
  | nil =>
    intro i lists o out seen used all_ pays seen_ h room
    have over : ¬ i < payloads.val.length := by
      have := pays.length_eq
      simp only [List.length_drop,List.length_nil] at this
      omega
    have next : core.slice.iter.IteratorSliceIter.next (⟨payloads,i⟩ : core.slice.iter.Iter (Slice Std.U8)) = ok (none,⟨payloads,i⟩) := by
      have : ¬ i < payloads.len.val := over
      simp only [core.slice.iter.IteratorSliceIter.next,dite_eq_right this]
    have empty : alloc.vec.Vec.is_empty out.extra_runs = ok true := by
      have := h.runs
      simp [alloc.vec.Vec.is_empty,this]
    rw [List.append_nil] at all_
    subst all_
    unfold bald_wasm_input_relocs.input_relocs.decode_relocations_loop
    rw [loop.eq_def]
    refine ⟨_,_,Straight.pass (x := ControlFlow.done _) ((Straight.pass next _).trans ((Straight.pass empty _).trans ((ite_eq_left rfl).trans
      ((ite_eq_right (by rw [h.quiet]; decide)).trans (Straight.pass (finish_ _) _))))) _,.inl ⟨rfl,o,out,used,h,?_⟩⟩
    rw [h.same]
  | cons l rest ih =>
    intro i lists o out seen used all_ pays seen_ h room
    have lt : i < payloads.val.length := by
      have := pays.length_eq
      simp only [List.length_drop,List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons lt] at pays room
    cases pays with
    | cons one pays =>
    simp only [total,List.map_cons,List.sum_cons] at room
    have next : core.slice.iter.IteratorSliceIter.next (⟨payloads,i⟩ : core.slice.iter.Iter (Slice Std.U8)) = ok (some payloads.val[i],⟨payloads,i+1⟩) := by
      have h : i < payloads.len.val := lt
      simp only [core.slice.iter.IteratorSliceIter.next,dite_eq_left h]
      rfl
    have new : l.1 ∉ lists.map (·.1) := by
      rw [← all_,List.map_append,List.map_cons,List.nodup_append] at nodup
      exact fun mem => nodup.2.2 _ mem _ List.mem_cons_self rfl
    obtain ⟨back,split,is_⟩ := deref_mut_ok seen
    obtain ⟨x,o1,seen1,out1,run,ends⟩ := decoding_step encodes awaits (customs := alloc.vec.Vec.deref customs) (by rw [deref_val]; exact at_) one new seen_ h (by omega)
    unfold bald_wasm_input_relocs.input_relocs.decode_relocations_loop
    rw [loop.eq_def]
    rcases ends with ⟨rfl,marks,h1⟩ | ⟨e,rfl⟩ | ⟨rfl,halt⟩
    · have := ih (i+1) (lists ++ [l]) o1 out1 (back seen1) (used + payloads.val[i].val.length) (by rw [← all_]; simp) pays (by rw [is_]; exact marks) h1
        (by simp only [total]; omega)
      unfold bald_wasm_input_relocs.input_relocs.decode_relocations_loop at this
      obtain ⟨x,o2,run2,good⟩ := this
      refine ⟨x,o2,(Straight.pass (x := ControlFlow.cont (o1,out1,back seen1,⟨payloads,i+1⟩)) ?_ _).trans run2,good⟩
      refine (Straight.pass next _).trans ((Straight.pass (x := alloc.vec.Vec.deref_mut seen) rfl _).trans ?_)
      rw [split]
      exact (Straight.pass run _).trans ((Straight.pass rfl _).trans (ite_eq_left rfl))
    · refine ⟨_,_,(Straight.pass (x := ControlFlow.done (.Err e,o1)) ?_ _).trans rfl,.inr (.inl ⟨_,rfl⟩)⟩
      refine (Straight.pass next _).trans ((Straight.pass (x := alloc.vec.Vec.deref_mut seen) rfl _).trans ?_)
      rw [split]
      exact (Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))
    · refine ⟨_,_,(Straight.pass (x := ControlFlow.done (.Ok false,o1)) ?_ _).trans rfl,.inr (.inr ⟨rfl,halt.more ?_⟩)⟩
      · refine (Straight.pass next _).trans ((Straight.pass (x := alloc.vec.Vec.deref_mut seen) rfl _).trans ?_)
        rw [split]
        exact (Straight.pass run _).trans ((Straight.pass rfl _).trans (ite_eq_right (by decide)))
      · rw [← all_]
        intro a mem
        rcases List.mem_append.mp mem with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (by rw [List.mem_singleton.mp m]; exact List.mem_cons_self)

/-- **All relocations of a file.** The payloads of its relocation sections are lists that the Lean linker reads and accepts, for different sections.
Then Bald gives each function, segment and custom section those that lie in it, or refuses the file, or needs wide records. -/
theorem decoded_all {R : Type} {inst : bald_wasm_object.object.relocations.Representation R T} {fits : Int → Bool} (encodes : Encodes inst fits means)
    {finish : alloc.vec.Vec T → bald_wasm_object.object.relocations.Relocations} (finish_ : ∀ v, inst.finish v = ok (finish v))
    {sections_ : Slice Std.U8} {o : Object} {kinds : List SymbolKind} (awaits : Awaits sections_ o kinds)
    (payloads : Slice (Slice Std.U8)) {all : List Listed} (nodup : (all.map (·.1)).Nodup) (pays : List.Forall₂ (Payload sections_) payloads.val all)
    (room : total payloads.val ≤ Std.Usize.max) :
    Settles means fits finish sections_ o all (bald_wasm_input_relocs.input_relocs.decode_relocations inst o sections_ payloads) := by
  obtain ⟨customs,place,at_⟩ := customs_placed (alloc.vec.Vec.deref o.custom) (Slice.len sections_)
    (fun c mem => by rw [deref_val] at mem; exact (List.getElem?_eq_some_iff.mp (awaits.inside c mem)).1) (by rw [deref_val]; exact awaits.apart)
  rw [deref_val] at at_
  obtain ⟨seen,fill,sv,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len sections_) rfl)
  obtain ⟨x,o',run,good⟩ := decoding_all encodes finish_ awaits at_ payloads nodup all 0 [] o
    { records := .new _, overlap := false, extra_runs := .new _, code_ref_funcs := false, custom_type_relocs := false } seen 0 rfl pays
    ⟨by rw [deref_val,sv]; simp,fun t lt => by rw [deref_val,sv,List.getElem?_replicate]; simp [lt]⟩
    ⟨rfl,forall₂_self _ fun c m => Filled.start (awaits.blank.1 c m),
      forall₂_self _ fun c m => Filled.start (awaits.blank.2.1 c m),
      forall₂_self _ fun c m => ⟨rfl,Filled.start (awaits.blank.2.2 c m)⟩,
      rfl,rfl,by simp,rfl,rfl⟩ (by simpa using room)
  refine ⟨x,o',?_,good⟩
  unfold bald_wasm_input_relocs.input_relocs.decode_relocations
  exact (Straight.pass place _).trans ((Straight.pass rfl _).trans ((Straight.pass fill _).trans ((Straight.pass rfl _).trans run)))

#print axioms decoded_all
end WasmParse
