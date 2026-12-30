import WasmParseFields

/-! Bald's loop over the relocations of one section. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (Fixup SymbolKind)
open WasmLink.Parse (home near settled)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem Laid.same {a b : Slice Part} (laid : Laid b) (same : places a = places b) : Laid a := by
  refine ⟨same ▸ laid.apart,fun c mem => ?_⟩
  have : placed c ∈ places b := same ▸ List.mem_map_of_mem mem
  obtain ⟨d,mem',eq⟩ := List.mem_map.mp this
  have h := laid.inside d mem'
  have h1 := congrArg WasmLink.Parse.Chunk.start eq
  have h2 := congrArg (fun x => x.bytes.size) eq
  simp only [placed,bytes_size] at h1 h2
  omega

/-- How a record of Bald's keeps a relocation. `fits` are the addends that it can hold, and `means` what a record means. -/
structure Encodes {R T : Type} (inst : bald_wasm_object.object.relocations.Representation R T) (fits : Int → Bool)
    (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) : Prop where
  run : ∀ k o i a, (WasmLink.rule k.val).isSome = true → ∃ x, inst.encode k o i a = ok x ∧
    ((fits a.val = true ∧ ∃ t, x = some t ∧ means t k o i a) ∨ (fits a.val = false ∧ x = none))

/-- A record says what a relocation of the Lean linker says. -/
def Entry {T : Type} (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (t : T) (f : Fixup) : Prop :=
  ∃ k o i a, means t k o i a ∧ k.val = f.kind ∧ o.val = f.offset ∧ f.target = (if k = 6#u8 then .type i.val else .symbol i.val) ∧ a.val = f.addend

abbrev Runs := alloc.vec.Vec (Std.Usize × Span)

/-- What Bald holds before it reads a section of relocations. -/
structure Before (T : Type) where
  chunks : Slice Part
  records : alloc.vec.Vec T
  runs : Runs
  refs : Bool
  types : Bool

/-- A chunk's records are those from number `base` on that belong to it. -/
def Spans (old : Span) (base : Nat) (at_ : List Nat) (i : Nat) (s : Span) : Prop :=
  if at_.count i = 0 then s = old else s.start.val = base + at_.countP (· < i) ∧ s.end.val = base + at_.countP (· < i) + at_.count i

/-- `f` is the operand of a `ref.func` in the code of its chunk. -/
def refers_to (chunks : Slice Part) (code : Bool) (f : Fixup) : Bool :=
  (chunks.val[home (places chunks) f]?).any fun c => refers code f.kind c.bytes.val (f.offset-c.start.val)

/-- What Bald holds after the relocations `found`. -/
structure After {T : Type} (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (z : Before T) (section_ : Std.U8) (found : List Fixup)
    (chunks : Slice Part) (records : alloc.vec.Vec T) (runs : Runs) (refs types : Bool) : Prop where
  same : places chunks = places z.chunks
  good : ∀ f ∈ found, settled (places z.chunks) f = true ∧ (WasmLink.rule f.kind).isSome = true
  records : ∃ rs, records.val = z.records.val ++ rs ∧ List.Forall₂ (Entry means) rs (found.map (near (places z.chunks)))
  part : ∀ i c c0, chunks.val[i]? = some c → z.chunks.val[i]? = some c0 →
    ∃ s, c = { flagged (found.any fun f => home (places z.chunks) f == i && tabled f.kind) c0 with relocs := s }
  /-- If the relocations come in the order of the chunks, then the records of each chunk stand together. -/
  spans : (found.map (home (places z.chunks))).Pairwise (· ≤ ·) → runs = z.runs ∧ ∀ i c c0, chunks.val[i]? = some c → z.chunks.val[i]? = some c0 →
    Spans c0.relocs z.records.val.length (found.map (home (places z.chunks))) i c.relocs
  few : runs.val.length ≤ z.runs.val.length + found.length
  refs : refs = (z.refs || found.any (refers_to z.chunks (section_ = 10#u8)))
  types : types = (z.types || (section_ = 0#u8 && found.any (·.kind == 6)))

theorem settled_none {chunks : Slice Part} {f : Fixup} (no : ∀ c ∈ chunks.val, ¬ Around c f.offset (f.offset+WasmLink.Parse.width f.kind)) :
    settled (places chunks) f = false := by
  by_contra yes
  obtain ⟨c,at_,holds⟩ := WasmLink.Parse.home_holds (by simpa using yes)
  rw [places_at] at at_
  obtain ⟨d,at',rfl⟩ := Option.map_eq_some_iff.mp at_
  refine no d (List.mem_of_getElem? at') ?_
  simpa [WasmLink.Parse.Item.holds,WasmLink.Parse.Chunk.item,placed,Around] using holds

theorem settled_some {chunks : Slice Part} (laid : Laid chunks) {f : Fixup} (known : (WasmLink.rule f.kind).isSome = true) {i : Nat} {c : Part}
    (at_ : chunks.val[i]? = some c) (around : Around c f.offset (f.offset+WasmLink.Parse.width f.kind)) :
    home (places chunks) f = i ∧
      settled (places chunks) f = WasmLink.Parse.padded (bytes c.bytes.val) (f.offset-c.start.val) (WasmLink.Parse.width f.kind) := by
  obtain ⟨r,rule⟩ := Option.isSome_iff_exists.mp known
  have here : (places chunks)[i]? = some (placed c) := by rw [places_at,at_]; rfl
  have := WasmLink.Parse.home_of laid.apart (WasmLink.Parse.width_pos rule) here
    (by simpa [WasmLink.Parse.Item.holds,WasmLink.Parse.Chunk.item,placed,Around] using around)
  refine ⟨this,?_⟩
  rw [settled,this,here]; rfl

/-! ## One more relocation -/

theorem flagged_placed (yes : Bool) (c : Part) (s : Span) : placed { flagged yes c with relocs := s } = placed c := by cases yes <;> rfl

theorem flagged_bytes (yes : Bool) (c : Part) (s : Span) : ({ flagged yes c with relocs := s } : Part).bytes = c.bytes := by cases yes <;> rfl
theorem flagged_start (yes : Bool) (c : Part) (s : Span) : ({ flagged yes c with relocs := s } : Part).start = c.start := by cases yes <;> rfl

theorem u32_cast (v : Std.Usize) (h : v.val < 2^32) : (UScalar.cast .U32 v).val = v.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

theorem Spans.add {old : Span} (none : ¬ old.start.val < old.end.val) {base : Nat} {at_ : List Nat} {i : Nat} {s s' : Span} {a : Bool} {n : Nat}
    (up : (at_ ++ [i]).Pairwise (· ≤ ·)) (is : Spans old base at_ i s) (n_ : n = base + at_.length) (g : Grows s n s' a) :
    a = false ∧ Spans old base (at_ ++ [i]) i s' := by
  have before : ∀ x ∈ at_, x ≤ i := fun x mem => (List.pairwise_append.mp up).2.2 x mem i (by simp)
  have split : at_.countP (· < i) + at_.count i = at_.length := by
    clear up is g n_
    induction at_ with
    | nil => rfl
    | cons x xs ih =>
      have := ih fun y mem => before y (List.mem_cons_of_mem _ mem)
      have := before x List.mem_cons_self
      rcases Nat.lt_or_ge x i with lt | ge
      · have ne : ¬ x = i := by omega
        simp [lt,ne]; omega
      · have e : x = i := by omega
        subst e; simp; omega
  have fresh : at_.countP (· < i) + 0 = (at_ ++ [i]).countP (· < i) := by simp
  have one : (at_ ++ [i]).count i = at_.count i + 1 := by simp
  unfold Spans at is ⊢
  rw [one,← fresh,ite_eq_right (by omega)]
  by_cases zero : at_.count i = 0
  · rw [ite_eq_left zero] at is
    subst is
    cases g with
    | first _ b e => exact ⟨rfl,by omega,by omega⟩
    | next h => exact absurd h none
    | apart h => exact absurd h none
  · rw [ite_eq_right zero] at is
    cases g with
    | first h => omega
    | next _ _ b e => exact ⟨rfl,by rw [b]; omega,by omega⟩
    | apart _ h => omega

theorem Spans.skip {old : Span} {base : Nat} {at_ : List Nat} {i j : Nat} {s : Span}
    (up : (at_ ++ [i]).Pairwise (· ≤ ·)) (ne : ¬ i = j) (is : Spans old base at_ j s) : Spans old base (at_ ++ [i]) j s := by
  have before : ∀ x ∈ at_, x ≤ i := fun x mem => (List.pairwise_append.mp up).2.2 x mem i (by simp)
  have one : (at_ ++ [i]).count j = at_.count j := by simp [ne]
  unfold Spans at is ⊢
  rw [one]
  by_cases zero : at_.count j = 0
  · rw [ite_eq_left zero] at is ⊢; exact is
  · rw [ite_eq_right zero] at is ⊢
    have mem : j ∈ at_ := List.count_pos_iff.mp (by omega)
    have := before j mem
    have : ¬ i < j := by omega
    simpa [this] using is

theorem flagged_again (a b : Bool) (c : Part) (s t : Span) :
    ({ flagged a { flagged b c with relocs := s } with relocs := t } : Part) = { flagged (b || a) c with relocs := t } := by
  cases a <;> cases b <;> first | rfl | skip
  have : ∀ x : Std.U8, x ||| 128#u8 ||| 128#u8 = x ||| 128#u8 := fun x =>
    (UScalar.eq_equiv_bv_eq _ _).mpr (by rw [Straight.bvOr,Straight.bvOr,BitVec.or_assoc]; simp)
  simp only [flagged,ite_true,Bool.or_self]
  rw [this]

abbrev LoopState (T : Type) := Span × Slice Std.U8 × Std.Usize × Slice Part × alloc.vec.Vec T × Bool × Runs × Bool × Bool × Std.Usize ×
  Std.Usize × Std.Usize × Std.Usize

abbrev Outcome (T : Type) := Answer Bool × Reader × Slice Part × alloc.vec.Vec T × Bool × Runs × Bool × Bool

/-- What does not change while the loop runs. -/
structure Section (R T : Type) where
  inst : bald_wasm_object.object.relocations.Representation R T
  symbols : Slice Symbol
  types : Std.Usize
  number : Std.U8
  base : Std.Usize

def turn {R T : Type} (z : Section R T) : LoopState T → Result (ControlFlow (LoopState T) (Outcome T)) :=
  fun (iter,s,i,chunks,v,b,runs,refs,types,prev,i1,i2,i3) =>
    bald_wasm_input_relocs.input_relocs.decode_section_loop.body z.inst z.symbols z.types z.number z.base iter s i chunks v b runs refs types prev i1 i2 i3

/-- The chunks after the relocations `found`, whether or not Bald has records of them all. -/
structure Marked (old : Slice Part) (found : List Fixup) (chunks : Slice Part) : Prop where
  same : places chunks = places old
  part : ∀ i c c0, chunks.val[i]? = some c → old.val[i]? = some c0 →
    ∃ s, c = { flagged (found.any fun f => home (places old) f == i && tabled f.kind) c0 with relocs := s }

theorem Marked.add {old chunks chunks' : Slice Part} {found : List Fixup} (h : Marked old found chunks) {f : Fixup} {i : Nat}
    (home_ : home (places old) f = i) {c : Part} (at_ : chunks.val[i]? = some c) {s : Span}
    (chunks_ : chunks'.val = chunks.val.set i { flagged (tabled f.kind) c with relocs := s }) : Marked old (found ++ [f]) chunks' := by
  have small : i < chunks.val.length := (List.getElem?_eq_some_iff.mp at_).1
  have count : chunks.val.length = old.val.length := by simpa [places] using congrArg List.length h.same
  obtain ⟨c0,at0⟩ : ∃ c0, old.val[i]? = some c0 := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨s0,c_⟩ := h.part i c c0 at_ at0
  refine ⟨?_,?_⟩
  · rw [← h.same]
    refine List.ext_getElem? fun k => ?_
    rw [places_at,places_at,chunks_,List.getElem?_set]
    by_cases e : i = k
    · subst e; rw [ite_eq_left rfl,ite_eq_left small,at_]; exact congrArg some (flagged_placed _ _ _)
    · simp [e]
  · intro k d d0 hd hd0
    rw [chunks_,List.getElem?_set] at hd
    by_cases e : i = k
    · subst e
      have e0 : c0 = d0 := Option.some.inj (at0.symm.trans hd0)
      subst e0
      have hd : { flagged (tabled f.kind) c with relocs := s } = d := by simpa [small] using hd
      refine ⟨s,?_⟩
      rw [← hd,c_,flagged_again]
      simp [home_]
    · have hd : chunks.val[k]? = some d := by simpa [e] using hd
      obtain ⟨s1,is⟩ := h.part k d d0 hd hd0
      refine ⟨s1,?_⟩
      have ne : (home (places old) f == k) = false := by simpa [home_] using e
      simp only [List.any_append,List.any_cons,List.any_nil,ne,Bool.false_and,Bool.or_false]
      exact is

theorem After.add {T : Type} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop} {old : Before T} {section_ : Std.U8} {found : List Fixup}
    {chunks chunks' : Slice Part} {v v' : alloc.vec.Vec T} {runs runs' : Runs} {refs types : Bool}
    (fresh : ∀ c ∈ old.chunks.val, ¬ c.relocs.start.val < c.relocs.end.val)
    (h : After means old section_ found chunks v runs refs types) {f : Fixup} (known : (WasmLink.rule f.kind).isSome = true)
    (good : settled (places old.chunks) f = true) {i : Nat} (home_ : home (places old.chunks) f = i) {c : Part} (at_ : chunks.val[i]? = some c)
    {s : Span} {a : Bool} (grows : Grows c.relocs v.val.length s a)
    (chunks_ : chunks'.val = chunks.val.set i { flagged (tabled f.kind) c with relocs := s }) {t : T} (records : v'.val = v.val ++ [t])
    (entry : Entry means t (near (places old.chunks) f)) (few : runs'.val.length ≤ runs.val.length + 1) (runs_ : a = false → runs' = runs) :
    After means old section_ (found ++ [f]) chunks' v' runs' (refs || refers (section_ = 10#u8) f.kind c.bytes.val (f.offset-c.start.val))
      (types || (section_ = 0#u8 && f.kind == 6)) := by
  obtain ⟨rs,rv,entries⟩ := h.records
  have small : i < chunks.val.length := (List.getElem?_eq_some_iff.mp at_).1
  have count : chunks.val.length = old.chunks.val.length := by simpa [places] using congrArg List.length h.same
  obtain ⟨c0,at0⟩ : ∃ c0, old.chunks.val[i]? = some c0 := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨s0,c_⟩ := h.part i c c0 at_ at0
  have vl : v.val.length = old.records.val.length + (found.map (home (places old.chunks))).length := by
    have := entries.length_eq
    rw [rv]; simp at this ⊢; omega
  have marked := (⟨h.same,h.part⟩ : Marked old.chunks found chunks).add home_ at_ chunks_
  refine ⟨?_,?_,⟨rs ++ [t],by rw [records,rv,List.append_assoc],?_⟩,?_,?_,?_,?_,?_⟩
  · exact marked.same
  · intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.good g mem
    · cases List.mem_singleton.mp mem; exact ⟨good,known⟩
  · rw [List.map_append]
    exact List.rel_append entries (.cons entry .nil)
  · exact marked.part
  · intro up
    rw [List.map_append,List.map_cons,List.map_nil,home_] at up ⊢
    obtain ⟨rest,spans⟩ := h.spans (List.pairwise_append.mp up).1
    have none_ := fresh c0 (List.mem_of_getElem? at0)
    obtain ⟨no,here⟩ := (spans i c c0 at_ at0).add none_ up vl grows
    refine ⟨(runs_ no).trans rest,fun k d d0 hd hd0 => ?_⟩
    rw [chunks_,List.getElem?_set] at hd
    by_cases e : i = k
    · subst e
      have e0 : c0 = d0 := Option.some.inj (at0.symm.trans hd0)
      subst e0
      have hd : { flagged (tabled f.kind) c with relocs := s } = d := by simpa [small] using hd
      rw [← hd]
      exact here
    · have hd : chunks.val[k]? = some d := by simpa [e] using hd
      exact (spans k d d0 hd hd0).skip up e
  · have := h.few
    simp; omega
  · rw [h.refs,List.any_append]
    have : refers_to old.chunks (section_ = 10#u8) f = refers (section_ = 10#u8) f.kind c.bytes.val (f.offset-c.start.val) := by
      rw [refers_to,home_,at0,c_,flagged_bytes,flagged_start]; rfl
    simp [this,Bool.or_assoc]
  · rw [h.types,List.any_append]
    cases decide (section_ = 0#u8) <;> simp [Bool.or_assoc]

/-- The loop gives up, for good or because an addend is wide. -/
def GivesUp {T : Type} (kinds : List SymbolKind) (types : Nat) (fits : Int → Bool) (old : Slice Part) (found : List Fixup) (r : Reader) (n : Nat)
    (x : Outcome T) : Prop :=
  (∃ e, x.1 = .Err e) ∨ x.1 = .Ok false ∧ ∃ k ws q, k ≤ n ∧ WasmLink.Parse.relocs kinds types k [] (input r) r.pos.val = .ok (ws,q) ∧
    (∃ f ∈ ws, fits f.addend = false) ∧ Marked old (found ++ ws) x.2.2.1

theorem relocs_after {symbols types} {b : ByteArray} (n : Nat) {p q : Nat} {found ws : List Fixup} (more : List Fixup)
    (h : WasmLink.Parse.relocs symbols types n found b p = .ok (ws,q)) :
    WasmLink.Parse.relocs symbols types n (more ++ found) b p = .ok (more ++ ws,q) := by
  induction n generalizing p found with
  | zero =>
    obtain ⟨rfl,rfl⟩ := WasmLink.Parse.get_pure.1 h
    exact WasmLink.Parse.get_pure.2 ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨f,p1,one,rest⟩ := WasmLink.Parse.get_bind.1 h
    refine WasmLink.Parse.get_bind.2 ⟨f,p1,one,?_⟩
    rw [List.append_assoc]
    exact ih rest

theorem GivesUp.more {T : Type} {kinds : List SymbolKind} {types : Nat} {fits : Int → Bool} {old : Slice Part} {found : List Fixup} {r : Reader}
    {n m : Nat} {x : Outcome T} (le : n ≤ m) (h : GivesUp kinds types fits old found r n x) : GivesUp kinds types fits old found r m x :=
  h.imp id fun ⟨no,k,ws,q,a,b⟩ => ⟨no,k,ws,q,by omega,b⟩

theorem GivesUp.later {T : Type} {kinds : List SymbolKind} {types : Nat} {fits : Int → Bool} {old : Slice Part} {found : List Fixup} {f : Fixup}
    {r r' : Reader} {n : Nat} {x : Outcome T} (same : r'.bytes = r.bytes) (read : WasmLink.Parse.reloc kinds types (input r) r.pos.val = .ok (f,r'.pos.val))
    (h : GivesUp kinds types fits old (found ++ [f]) r' n x) : GivesUp kinds types fits old found r (n+1) x := by
  rcases h with bad | ⟨no,k,ws,q,le,run,⟨g,mem,wide⟩,marked⟩
  · exact .inl bad
  · refine .inr ⟨no,k+1,f :: ws,q,by omega,?_,⟨g,List.mem_cons_of_mem _ mem,wide⟩,by simpa using marked⟩
    refine WasmLink.Parse.get_bind.2 ⟨f,_,read,?_⟩
    rw [show input r = input r' by rw [input,input,same]]
    simpa using relocs_after k [f] run

/-- Each field ends before the next one starts. -/
def Clear (fs : List Fixup) : Prop := fs.IsChain fun f g => f.offset + WasmLink.Parse.width f.kind ≤ g.offset

/-- Where the last field ends. -/
def stopOf (fs : List Fixup) : Nat := (fs.getLast?.map fun f => f.offset + WasmLink.Parse.width f.kind).getD 0

/-- `b` tells whether fields can overlap, if `late` told so before. -/
def Quiet (late : Bool) (found : List Fixup) (prev : Std.Usize) (b : Bool) : Prop :=
  prev.val = stopOf found ∧ (late = false → Clear found → b = false)

theorem Quiet.add {late : Bool} {found : List Fixup} {prev prev' : Std.Usize} {b b' : Bool} (h : Quiet late found prev b) {f : Fixup}
    (stop : prev'.val = f.offset + WasmLink.Parse.width f.kind) (grows : b' = true → b = true ∨ f.offset < prev.val) : Quiet late (found ++ [f]) prev' b' := by
  refine ⟨by simp [stopOf,stop],fun no clear => ?_⟩
  unfold Clear at clear
  rw [List.isChain_append] at clear
  obtain ⟨before,-,last⟩ := clear
  cases e : b' with
  | false => rfl
  | true =>
    rcases grows e with old | near
    · exact absurd (h.2 no before) (by rw [old]; simp)
    · rw [h.1,stopOf] at near
      cases l : found.getLast? with
      | none => rw [l] at near; simp at near
      | some x =>
        rw [l] at near
        have := last x (by rw [l]; rfl) f (by simp)
        simp at near; omega

theorem field_reads {R T : Type} {z : Section R T} {fits : Int → Bool} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop}
    (encodes : Encodes z.inst fits means) {kinds : List SymbolKind} (kinds_ : Kinds z.symbols kinds) {old : Before T} (laid : Laid old.chunks)
    (fresh : ∀ c ∈ old.chunks.val, ¬ c.relocs.start.val < c.relocs.end.val) (numbers : z.base.val + old.chunks.val.length ≤ Std.Usize.max)
    {found : List Fixup} {lo hi : Std.Usize} (lt : lo.val < hi.val) (r : Reader) (taken : found.length ≤ r.pos.val)
    (room : old.records.val.length + r.bytes.val.length ≤ Std.Usize.max) (room' : old.runs.val.length + r.bytes.val.length ≤ Std.Usize.max)
    {chunks : Slice Part} {v : alloc.vec.Vec T} {b : Bool} {runs : Runs} {refs types : Bool} (h : After means old z.number found chunks v runs refs types)
    {prev : Std.Usize} {last : Home} (kept : Kept chunks last) :
    Does r (WasmLink.Parse.field kinds z.types.val (places old.chunks) fits)
      (fun x r' w => ∃ j chunks' v' b' runs' refs' types' prev' last', x = ControlFlow.cont (⟨j,hi⟩,r'.bytes,r'.pos,chunks',v',b',runs',refs',types',
          prev',last'.index,last'.start,last'.end) ∧ j.val = lo.val + 1 ∧ found.length + 1 ≤ r'.pos.val ∧
        WasmLink.Parse.reloc kinds z.types.val (input r) r.pos.val = .ok (w,r'.pos.val) ∧
        After means old z.number (found ++ [w]) chunks' v' runs' refs' types' ∧ Kept chunks' last' ∧
        prev'.val = w.offset + WasmLink.Parse.width w.kind ∧ (b' = true → b = true ∨ w.offset < prev.val))
      (fun x => ∃ y, x = ControlFlow.done y ∧ GivesUp kinds z.types.val fits old.chunks found r 1 y)
      (turn z (⟨lo,hi⟩,r.bytes,r.pos,chunks,v,b,runs,refs,types,prev,last.index,last.start,last.end)) := by
  obtain ⟨j,next,jv⟩ := next_some lo hi lt
  have laid' : Laid chunks := laid.same h.same
  have count : chunks.val.length = old.chunks.val.length := by simpa [places] using congrArg List.length h.same
  obtain ⟨rs,rv,entries⟩ := h.records
  have vl : v.val.length = old.records.val.length + found.length := by
    have := entries.length_eq
    rw [rv]; simp at this ⊢; omega
  unfold turn bald_wasm_input_relocs.input_relocs.decode_section_loop.body WasmLink.Parse.field
  refine Does.as ?_ (Straight.pass next _)
  dsimp only
  refine Does.then (reloc_reads kinds_ z.types r).read ?_ ?_
  case refine_2 =>
    rintro _ ⟨e,s,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,.inl ⟨_,rfl⟩⟩
  rintro _ r1 f same ⟨⟨val,rfl,said⟩,read⟩
  obtain ⟨small,moves⟩ := WasmLink.Parse.reloc_moves read
  rw [size_input] at small
  obtain ⟨rule,known⟩ := Option.isSome_iff_exists.mp said.known
  obtain ⟨width,wrun,wv⟩ := width_ok (by rw [said.kind]; exact known)
  have wv : width.val = WasmLink.Parse.width f.kind := by rw [wv,WasmLink.Parse.width,known]; rfl
  have wpos := WasmLink.Parse.width_pos known
  refine Does.as ?_ (Straight.pass rfl _)
  have six : (if z.number = 0#u8 then ok (decide (val.kind = 6#u8)) else ok false : Result Bool) = ok (z.number = 0#u8 && f.kind == 6) := by
    rw [← said.kind]
    by_cases m : z.number = 0#u8
    · rw [ite_eq_left m]
      have : decide (val.kind = 6#u8) = (val.kind.val == 6) := by
        refine Bool.eq_iff_iff.mpr ?_
        rw [decide_eq_true_eq,beq_iff_eq]
        exact ⟨fun h => by rw [h]; rfl,fun h => literal h⟩
      simp [m,this]
    · simp [m]
  refine Does.as ?_ (Straight.pass six _)
  refine Does.as ?_ (Straight.pass wrun _)
  refine Does.as ?_ (Straight.pass rfl _)
  have sum := Std.Usize.checked_add_bv_spec val.offset width
  cases added : Std.Usize.checked_add val.offset width with
  | none =>
    rw [added] at sum
    have past : Std.Usize.max < val.offset.val + width.val := sum
    refine Does.check (fun yes => ?_) (fun _ => ?_)
    · refine absurd yes ?_
      rw [Bool.not_eq_true]
      refine settled_none fun c mem near => ?_
      have := laid.inside c mem
      have := near.2
      rw [← said.offset,← wv] at this
      omega
    · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl)),_,rfl,.inl ⟨_,rfl⟩⟩
  | some fin =>
    rw [added] at sum
    have fv : fin.val = f.offset + WasmLink.Parse.width f.kind := by rw [sum.2.1,said.offset,wv]
    refine Does.as ?_ (Straight.pass rfl _)
    refine Does.as ?_ (Straight.pass rfl _)
    dsimp only
    rcases or_find_found laid' kept (z.number = 10#u8) (offset := val.offset) (fin := fin) (by rw [fv,said.offset]; omega) with
      ⟨home_,i,c,find,homes,around⟩ | ⟨find,none_⟩
    · refine Does.as ?_ (Straight.pass find _)
      refine Does.as ?_ (Straight.pass rfl _)
      refine Does.as ?_ (Straight.pass rfl _)
      dsimp only
      have around' : Around c f.offset (f.offset+WasmLink.Parse.width f.kind) := by rw [← said.offset,← wv,← sum.2.1]; exact around
      obtain ⟨home1,settled1⟩ := settled_some laid' said.known homes.chunk around'
      rw [h.same] at home1 settled1
      obtain ⟨c0,at0⟩ : ∃ c0, old.chunks.val[i]? = some c0 :=
        ⟨_,List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp homes.chunk).1)⟩
      have within : i < chunks.val.length := (List.getElem?_eq_some_iff.mp homes.chunk).1
      obtain ⟨off,sub,wsub,ov⟩ := Straight.minusSize val.offset home_.start (by rw [homes.start]; exact around.1)
      rw [said.offset,homes.start] at ov
      have borrow : Slice.index_mut_usize chunks home_.index = ok (c,Slice.set chunks home_.index) := by
        have at_ : chunks[home_.index]? = some c := by change chunks.val[home_.index.val]? = _; rw [homes.index]; exact homes.chunk
        simp [Slice.index_mut_usize,Slice.index_usize,at_]
      have vn : (alloc.vec.Vec.len v).val = v.val.length := by simp
      obtain ⟨x,c1,add,post⟩ := field_added (c := c) (code := z.number = 10#u8) (kind := val.kind) (offset := off) (width := width)
        (n := alloc.vec.Vec.len v) (by rw [ov,wv]; have := around'.1; have := around'.2; omega) (by omega) (by rw [vn]; omega)
      rw [ov,wv,← settled1,vn,said.kind] at post
      first
        | refine Does.as ?_ (Straight.pass sub _)
        | refine Does.as ?_ (Straight.pass (congrArg ok wsub) _)
      refine Does.as ?_ (Straight.pass borrow _)
      refine Does.as ?_ (Straight.pass add _)
      refine Does.check (fun yes => ?_) (fun no => ?_)
      case refine_2 =>
        rw [no] at post
        have post : x = .Err () := post
        subst post
        exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl),_,rfl,.inl ⟨_,rfl⟩⟩
      rw [ite_eq_left yes] at post
      obtain ⟨s,a,rfl,rfl,grows⟩ := post
      refine Does.as ?_ (Straight.pass rfl _)
      dsimp only
      obtain ⟨runs',extend,wextend,few,runs_⟩ : ∃ w, (if a = true then do
            let i4 ← z.base + home_.index
            bald_wasm_input_relocs.input_relocs.extend_runs runs i4 (alloc.vec.Vec.len v)
          else ok runs) = ok w ∧ (if a = true then do
            let i4 ← lift (Std.Usize.wrapping_add z.base home_.index)
            bald_wasm_input_relocs.input_relocs.extend_runs runs i4 (alloc.vec.Vec.len v)
          else ok runs) = ok w ∧ w.val.length ≤ runs.val.length + 1 ∧ (a = false → w = runs) := by
        cases a with
        | false => exact ⟨runs,rfl,rfl,by omega,fun _ => rfl⟩
        | true =>
          obtain ⟨n,sum,wsum,-⟩ := Straight.plusSize z.base home_.index (by rw [homes.index]; omega)
          have := h.few
          obtain ⟨w,run,few⟩ := runs_extended runs n (alloc.vec.Vec.len v) (by rw [vn]; omega) (by omega)
          exact ⟨w,(ite_eq_left rfl).trans ((Straight.pass sum _).trans run),
            (ite_eq_left rfl).trans ((Straight.pass (congrArg ok wsum) _).trans run),few,fun h => by cases h⟩
      first
        | refine Does.as ?_ (Straight.pass extend _)
        | refine Does.as ?_ (Straight.pass wextend _)
      refine Does.as ?_ (Straight.pass rfl _)
      refine Does.as ?_ (Straight.pass rfl _)
      have ow : off.val < 2^32 := by have := said.within; rw [said.offset] at this; omega
      obtain ⟨y,encode,out⟩ := encodes.run val.kind (UScalar.cast .U32 off) (UScalar.cast .U32 val.index) val.addend (by rw [said.kind]; exact said.known)
      rw [said.addend] at out
      refine Does.as ?_ (Straight.pass encode _)
      rcases out with ⟨fits_,t,rfl,means_⟩ | ⟨wide,rfl⟩
      · refine Does.check (fun _ => ?_) (fun no => absurd (fits_.symm.trans no) (by simp))
        dsimp only
        obtain ⟨v',push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec v t (by omega))
        refine (Does.pure ?_).as (Straight.pass push _)
        refine ⟨j,Slice.set chunks home_.index { flagged (tabled f.kind) c with relocs := s },v',_,runs',_,_,fin,home_,rfl,jv,by omega,read,?_,
          .inl ⟨i,{ flagged (tabled f.kind) c with relocs := s },homes.index,?_,?_,?_⟩,fv,?_⟩
        · refine h.add fresh said.known yes home1 homes.chunk grows (by simp [homes.index]) pv ⟨_,_,_,_,means_,said.kind,?_,?_,said.addend⟩ few runs_
          · rw [u32_cast _ ow,ov,near,home1,places_at,at0]
            obtain ⟨s0,c_⟩ := h.part i c c0 homes.chunk at0
            rw [c_,flagged_start]; rfl
          · rw [u32_cast _ said.index]; exact said.target
        · simp [homes.index,within]
        · rw [flagged_start]; exact homes.start
        · rw [flagged_start,flagged_bytes]; exact homes.fin
        · intro yes
          simp only [Bool.or_eq_true,decide_eq_true_eq] at yes
          rcases yes with old | near
          · exact .inl old
          · exact .inr (said.offset ▸ (show val.offset.val < prev.val from near))
      · refine Does.check (fun yes => absurd (wide.symm.trans yes) (by simp)) (fun _ => ?_)
        refine ⟨_,rfl,_,rfl,.inr ⟨rfl,1,[f],_,by omega,WasmLink.Parse.get_bind.2 ⟨f,_,read,WasmLink.Parse.get_pure.2 ⟨rfl,rfl⟩⟩,⟨f,by simp,wide⟩,?_⟩⟩
        exact (⟨h.same,h.part⟩ : Marked old.chunks found chunks).add home1 homes.chunk (by simp [homes.index]; rfl)
    · refine Does.as ?_ (Straight.pass find _)
      refine Does.check (fun yes => ?_) (fun _ => ?_)
      · refine absurd yes ?_
        rw [Bool.not_eq_true,← h.same]
        refine settled_none fun c mem near => none_ c mem ?_
        rw [said.offset,fv]; exact near
      · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl)),_,rfl,.inl ⟨_,rfl⟩⟩

/-! ## All relocations of a section -/

/-- The loop has read all of them, and Bald holds `After`. -/
def Finished {T : Type} (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (old : Before T) (late : Bool) (section_ : Std.U8) (x : Outcome T)
    (r : Reader) (found : List Fixup) : Prop :=
  ∃ chunks v b runs refs types, x = (.Ok true,r,chunks,v,b,runs,refs,types) ∧ After means old section_ found chunks v runs refs types ∧
    (late = false → Clear found → b = false)

theorem fields_read {R T : Type} {z : Section R T} {fits : Int → Bool} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop}
    (encodes : Encodes z.inst fits means) {kinds : List SymbolKind} (kinds_ : Kinds z.symbols kinds) {old : Before T} (laid : Laid old.chunks)
    (fresh : ∀ c ∈ old.chunks.val, ¬ c.relocs.start.val < c.relocs.end.val) (numbers : z.base.val + old.chunks.val.length ≤ Std.Usize.max)
    (n : Nat) {found : List Fixup} {lo hi : Std.Usize} (left : lo.val + n = hi.val) (r : Reader) (taken : found.length ≤ r.pos.val)
    (room : old.records.val.length + r.bytes.val.length ≤ Std.Usize.max) (room' : old.runs.val.length + r.bytes.val.length ≤ Std.Usize.max)
    {chunks : Slice Part} {v : alloc.vec.Vec T} {b : Bool} {runs : Runs} {refs types : Bool} (h : After means old z.number found chunks v runs refs types)
    {late : Bool} {prev : Std.Usize} (quiet : Quiet late found prev b) {last : Home} (kept : Kept chunks last) :
    Does r (WasmLink.Parse.fields kinds z.types.val (places old.chunks) fits n found) (Finished means old late z.number) (GivesUp kinds z.types.val fits old.chunks found r n)
      (loop (turn z) (⟨lo,hi⟩,r.bytes,r.pos,chunks,v,b,runs,refs,types,prev,last.index,last.start,last.end)) := by
  induction n generalizing found lo chunks v b runs refs types prev last r with
  | zero =>
    rw [loop.eq_def]
    have run : turn z (⟨lo,hi⟩,r.bytes,r.pos,chunks,v,b,runs,refs,types,prev,last.index,last.start,last.end) =
        ok (.done (.Ok true,r,chunks,v,b,runs,refs,types)) := by
      unfold turn bald_wasm_input_relocs.input_relocs.decode_section_loop.body
      exact Straight.pass (next_none lo hi (by omega)) _
    refine Does.as ?_ (Straight.pass run _)
    exact Does.pure ⟨_,_,_,_,_,_,rfl,h,quiet.2⟩
  | succ n ih =>
    rw [loop.eq_def]
    refine Does.then (field_reads encodes kinds_ laid fresh numbers (by omega) r taken room room' h kept) ?_ ?_
    · rintro _ r' w same ⟨j,chunks',v',b',runs',refs',types',prev',last',rfl,jv,taken',read,h',kept',stop,grows⟩
      obtain ⟨x,run,ends⟩ := ih (lo := j) (by omega) r' (by simpa using taken') (by rw [same]; exact room) (by rw [same]; exact room') h' (quiet.add stop grows) kept'
      exact ⟨x,run,ends.imp id fun ⟨no,up⟩ => ⟨no,up.later same read⟩⟩
    · rintro _ ⟨y,rfl,up⟩
      exact ⟨y,rfl,up.more (by omega)⟩

/-- What `decode_section` returns, with its list of what was found in front of it. -/
def Decodes {T : Type} (means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop) (old : Before T) (late : Bool) (section_ : Std.U8)
    (x : Answer Bool × Reader × Slice Part × bald_wasm_input_relocs.input_relocs.Decoded T) (r : Reader) (found : List Fixup) : Prop :=
  ∃ chunks out, x = (.Ok true,r,chunks,out) ∧ After means old section_ found chunks out.records out.extra_runs out.code_ref_funcs out.custom_type_relocs ∧
    (late = false → Clear found → out.overlap = false)

/-- `decode_section` stops at an addend that its records cannot hold, after some of the relocations of `b` from position `p`. -/
def Stops (kinds : List SymbolKind) (types : Nat) (fits : Int → Bool) (old : Slice Part) (b : ByteArray) (p : Nat) (chunks : Slice Part) : Prop :=
  ∃ n p1 k ws q, Codec.u32.get b p = .ok (n,p1) ∧ k ≤ n ∧ WasmLink.Parse.relocs kinds types k [] b p1 = .ok (ws,q) ∧
    (∃ f ∈ ws, fits f.addend = false) ∧ Marked old ws chunks

/-- **Bald reads the relocations of one section as `Parse.fieldList` does.** -/
theorem section_reads {R T : Type} {z : Section R T} {fits : Int → Bool} {means : T → Std.U8 → Std.U32 → Std.U32 → Std.I64 → Prop}
    (encodes : Encodes z.inst fits means) {kinds : List SymbolKind} (kinds_ : Kinds z.symbols kinds) {chunks : Slice Part} (laid : Laid chunks)
    (fresh : ∀ c ∈ chunks.val, ¬ c.relocs.start.val < c.relocs.end.val) (numbers : z.base.val + chunks.val.length ≤ Std.Usize.max) (r : Reader)
    {out : bald_wasm_input_relocs.input_relocs.Decoded T}
    (room : out.records.val.length + r.bytes.val.length ≤ Std.Usize.max) (room' : out.extra_runs.val.length + r.bytes.val.length ≤ Std.Usize.max) :
    Does r (WasmLink.Parse.fieldList kinds z.types.val (places chunks) fits)
      (Decodes means ⟨chunks,out.records,out.extra_runs,out.code_ref_funcs,out.custom_type_relocs⟩ out.overlap z.number)
      (fun x => (∃ e, x.1 = .Err e) ∨ x.1 = .Ok false ∧ Stops kinds z.types.val fits chunks (input r) r.pos.val x.2.2.1)
      (bald_wasm_input_relocs.input_relocs.decode_section z.inst r z.symbols z.types z.number z.base chunks out) := by
  unfold bald_wasm_input_relocs.input_relocs.decode_section WasmLink.Parse.fieldList
  refine Does.then (u32_reads r).read ?_ ?_
  case refine_2 =>
    rintro _ ⟨e,s,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),.inl ⟨_,rfl⟩⟩
  rintro _ r1 n same ⟨⟨v,rfl,is⟩,read⟩
  simp only [Same] at is
  subst is
  have stop : r1.pos.val ≤ (Slice.len r1.bytes).val := by
    have := u32_end read
    rw [size_input,← same] at this
    simpa using this
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  obtain ⟨b,div,-⟩ : ∃ b, a / 3#usize = ok b ∧ True := by
    obtain ⟨b,run,-⟩ := UScalar.div_spec a (y := 3#usize) (by decide)
    exact ⟨b,run,trivial⟩
  refine Does.as ?_ (Straight.pass rfl _)
  refine Does.as ?_ (Straight.pass rfl _)
  first
    | refine Does.as ?_ (Straight.pass sub _)
    | refine Does.as ?_ (Straight.pass (congrArg ok wsub) _)
  refine Does.as ?_ (Straight.pass div _)
  refine Does.as ?_ (Straight.pass rfl _)
  refine Does.as ?_ (Straight.pass rfl _)
  have empty : After means ⟨chunks,out.records,out.extra_runs,out.code_ref_funcs,out.custom_type_relocs⟩ z.number [] chunks out.records
      out.extra_runs out.code_ref_funcs out.custom_type_relocs := by
    refine ⟨rfl,by simp,⟨[],by simp,.nil⟩,?_,?_,by simp,by simp,by simp⟩
    · intro i c c0 a b
      cases Option.some.inj (a.symm.trans b)
      exact ⟨c.relocs,rfl⟩
    · refine fun _ => ⟨rfl,fun i c c0 a b => ?_⟩
      cases Option.some.inj (a.symm.trans b)
      simp [Spans]
  refine Does.map (fields_read encodes kinds_ (old := ⟨chunks,out.records,out.extra_runs,out.code_ref_funcs,out.custom_type_relocs⟩) laid fresh numbers
    v.val (lo := 0#usize) (hi := UScalar.cast .Usize v) (by rw [index_val]; simp) r1 (by simp) (by rw [same]; exact room) (by rw [same]; exact room')
    empty (late := out.overlap) (b := out.overlap) (prev := 0#usize) ⟨rfl,fun no _ => no⟩ (last := ⟨core.num.Usize.MAX,1#usize,0#usize⟩) (.inr ⟨by decide,rfl⟩)) ?_ ?_
  · rintro _ r' w _ ⟨chunks',v',b',runs',refs',types',rfl,h,quiet⟩
    exact ⟨_,rfl,_,_,rfl,h,quiet⟩
  · rintro ⟨x1,x2,x3,x4,x5,x6,x7,x8⟩ up
    refine ⟨_,rfl,up.imp id fun ⟨no,k,ws,q,le,run,wide,marked⟩ => ⟨no,v.val,r1.pos.val,k,ws,q,read,le,?_,wide,marked⟩⟩
    rw [show input r = input r1 by rw [input,input,same]]
    exact run

#print axioms section_reads
end WasmParse
