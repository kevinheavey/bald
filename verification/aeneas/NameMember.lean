import NameShard

/-! What one member adds to the table of archive names: each row that defines a name, in the order of the rows. A table of one
shard reads the rows themselves, and a larger one those that were routed to the shard. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_scan_order
open bald_resolve_lazy_shard.bald_resolve_extract_types bald_resolve_lazy_shard.bald_input_facts.member
open NameProviders (number start)
open NameShard (Filled Later)
namespace NameMember
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem member_new {i : Std.Usize} (small : i.val < 2 ^ 32 - 1) : ∃ m, MemberIndex.new i = ok (some m) ∧ number m = i.val := by
  obtain ⟨r, go, yes, -⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  obtain ⟨x, rfl, ex⟩ := yes (by scalar_tac)
  have spec := core.num.checked_add_UScalar_bv_spec 1#u32 x
  rw [show core.num.checked_add_UScalar 1#u32 x = Std.U32.checked_add 1#u32 x from rfl] at spec
  cases c : Std.U32.checked_add 1#u32 x with
  | none => rw [c] at spec; dsimp only at spec; scalar_tac
  | some z =>
    rw [c] at spec
    dsimp only at spec
    have ez : z.val = 1 + x.val := spec.2.1
    have pos : z.val ≠ 0 := by omega
    refine ⟨⟨⟨z, pos⟩⟩, ?_, by show z.val - 1 = _; omega⟩
    unfold MemberIndex.new
    refine (Straight.pass go _).trans ?_
    refine (Straight.pass (x := some x) rfl _).trans ?_
    refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue x) rfl _).trans ?_
    refine (Straight.pass (x := (⟨⟨1#u32, by decide⟩⟩ : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)) rfl _).trans ?_
    refine (Straight.pass (x := some ⟨⟨z, pos⟩⟩) ?_ _).trans
      (by simp [core.option.Option.map, MemberIndex.constructor, P.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerMemberIndex.call_once])
    unfold core.num.nonzero.NonZeroU32NonZeroU32Inner.checked_add
    show (match Std.U32.checked_add 1#u32 x with | none => _ | some c => _) = _
    rw [c]
    simp [pos]

/-- One bit of a word. -/
theorem bit (x m : Std.U32) (k : Nat) (h : m.val = 2 ^ k) : (x &&& m != 0#u32) = decide (x.val / 2 ^ k % 2 = 1) := by
  have v : (x &&& m).val = 2 ^ k * (x.val / 2 ^ k % 2) := by
    rw [UScalar.val_and, h, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_comm]
    have : x.val / 2 ^ k % 2 = 0 ∨ x.val / 2 ^ k % 2 = 1 := by omega
    rcases this with e | e <;> simp [e]
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine Bool.eq_iff_iff.mpr (bne_iff_ne.trans (Iff.trans ?_ decide_eq_true_iff.symm))
  refine (not_congr (UScalar.eq_equiv _ _)).trans ?_
  rw [v]
  show ¬ 2 ^ k * (x.val / 2 ^ k % 2) = 0 ↔ _
  rw [Nat.mul_eq_zero]
  omega

/-- What a row defines. Only a strong data definition is real, for GNU ld. -/
def said (kind : Option LazyKind) (flags : Std.U32) (lld : Bool) : Option RowDefinition :=
  match kind with
  | none | some .StrongUndef | some .WeakUndef => none
  | some .Def | some .Common => some ⟨false, decide (flags.val % 2 = 1)⟩
  | some .StrongDef => some ⟨lld || decide (flags.val / 8 % 2 = 0), decide (flags.val % 2 = 1)⟩

theorem said_exact (kind : Option LazyKind) (flags : Std.U32) (lld : Bool) : RowDefinition.of kind flags lld = ok (said kind flags lld) := by
  have one : (flags &&& GsymMeta.DEFAULT_VERSION != 0#u32) = decide (flags.val % 2 = 1) := by
    have := bit flags GsymMeta.DEFAULT_VERSION 0 (by unfold GsymMeta.DEFAULT_VERSION; rfl)
    simpa using this
  have eight : decide (flags &&& GsymMeta.NON_DATA_DEFINITION = 0#u32) = decide (flags.val / 8 % 2 = 0) := by
    have := bit flags GsymMeta.NON_DATA_DEFINITION 3 (by unfold GsymMeta.NON_DATA_DEFINITION; rfl)
    have e : (flags &&& GsymMeta.NON_DATA_DEFINITION = 0#u32) ↔ ¬ flags.val / 8 % 2 = 1 := by
      have := congrArg (· = true) this
      simp only [bne_iff_ne, decide_eq_true_eq, eq_iff_iff] at this
      exact (Decidable.not_iff_comm.mp this).symm
    exact decide_eq_decide.mpr (e.trans (by omega))
  unfold RowDefinition.of
  rcases kind with - | k
  · rfl
  · cases k <;> cases lld <;> simp [lift, said, one, eight]

abbrev Versioned := MemberIndex × Std.Usize × Bool

/-- What the shard holds after the definitions `ds`, with the ones that have a default version in `vs`. -/
structure Holds (o : ScanOrder) (ds : List Definition) (vs : List Versioned) (from_ : Std.Usize) (size : Nat) (s : Shard)
    (slots : Slice (Option Metadata)) : Prop where
  filled : Filled o ds s slots.val
  later : Later ds s
  versioned : s.versioned.val = vs
  begins : s.start = from_
  size : slots.val.length = size

/-- The inputs of the shard: an archive's members are in a row, and there is a slot for each definition. -/
structure Fits (o : ScanOrder) (from_ : Std.Usize) (size total : Nat) : Prop where
  rowed : NameHeads.Rowed (start o)
  space : total ≤ size
  room : (from_.val + size) * 4 ≤ Usize.max

/-- The definitions so far come from members up to `file`. -/
def Upto (o : ScanOrder) (file : Nat) (ds : List Definition) : Prop :=
  (ds.Pairwise fun a b => number a.member ≤ number b.member) ∧ ∀ d ∈ ds, number d.member ≤ file ∧ file < o.start.val.length

/-- One definition: its version note, and its place in the table. -/
theorem step_exact {o : ScanOrder} {ds : List Definition} {vs : List Versioned} {from_ : Std.Usize} {size total : Nat} {s : Shard}
    {slots : Slice (Option Metadata)} {d : Definition} {file : Nat} (fits : Fits o from_ size total) (h : Holds o ds vs from_ size s slots)
    (few : vs.length ≤ ds.length) (more : ds.length < total) (upto : Upto o file ds) (inside : file < o.start.val.length) (here : number d.member = file)
    (archive : d.archive.val = start o file) (versioned : Bool) (row : Std.Usize) {β : Type}
    (rest : Shard × Slice (Option Metadata) → Result β) :
    ∃ t after, ((if versioned then (do let v ← alloc.vec.Vec.push s.versioned (d.member, row, d.real); ok { s with versioned := v }) else ok s) >>=
        fun s1 => s1.add o slots d >>= rest) = rest (t, after) ∧
      Holds o (ds ++ [d]) (vs ++ if versioned then [(d.member, row, d.real)] else []) from_ size t after ∧ Upto o file (ds ++ [d]) := by
  have cap : slots.val.length ≤ Usize.max := slots.property
  have := fits.space
  have upto' : Upto o file (ds ++ [d]) := by
    refine ⟨List.pairwise_append.mpr ⟨upto.1, by simp, fun a ha b hb => ?_⟩, fun x hx => ?_⟩
    · simp only [List.mem_singleton] at hb; rw [hb, here]; exact (upto.2 a ha).1
    · rcases List.mem_append.mp hx with hx | hx
      · exact upto.2 x hx
      · simp only [List.mem_singleton] at hx; rw [hx, here]; exact ⟨Nat.le_refl _, inside⟩
  obtain ⟨s1, noted, names, later, begins, vs1⟩ : ∃ s1 : Shard, (if versioned then (do let v ← alloc.vec.Vec.push s.versioned (d.member, row, d.real); ok { s with versioned := v })
      else ok s) = ok s1 ∧ Filled o ds s1 slots.val ∧ Later ds s1 ∧ s1.start = from_ ∧
        s1.versioned.val = vs ++ if versioned then [(d.member, row, d.real)] else [] := by
    cases versioned with
    | false => exact ⟨s, rfl, h.filled, h.later, h.begins, by simp [h.versioned]⟩
    | true =>
      obtain ⟨v, run, ev⟩ := Straight.result (alloc.vec.Vec.push_spec s.versioned (d.member, row, d.real) (by
        show s.versioned.val.length < _
        rw [h.versioned]; have := h.size; omega))
      have f := h.filled
      exact ⟨{ s with versioned := v }, (Straight.pass run _), ⟨f.once, f.used, f.lists, f.few, f.known, f.bare, f.at_⟩, h.later, h.begins, by rw [ev, h.versioned]; rfl⟩
  obtain ⟨t, after, run, f, l, start_, size_, vs2⟩ := NameShard.add_exact (d := d) names later fits.rowed upto'.1
    (fun x hx => Nat.lt_of_le_of_lt (upto'.2 x hx).1 inside) (by rw [here]; exact archive) (by rw [h.size]; omega) (by rw [h.size, begins]; exact fits.room)
  refine ⟨t, after, ?_, ⟨f, l, by rw [vs2, vs1], start_.trans begins, size_.trans h.size⟩, upto'⟩
  exact (Straight.pass noted _).trans (Straight.pass run _)

/-- The routed definition: its row, and the two flags in the top bits. -/
def Reads (r : Route) (real versioned : Bool) (row : Std.Usize) : Prop :=
  real = decide (r.row.val / 2 ^ 31 % 2 = 1) ∧ versioned = decide (r.row.val / 2 ^ 30 % 2 = 1) ∧ row.val = r.row.val % 2 ^ 30

private theorem tops : Route.REAL = ok 2147483648#u32 ∧ Route.VERSIONED = ok 1073741824#u32 := by
  unfold Route.REAL Route.VERSIONED
  constructor
  · refine (Straight.shl 1#u32 31#i32 (by decide)).trans (congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_))
    show (1#32 <<< 31) = 2147483648#32
    decide
  · refine (Straight.shl 1#u32 30#i32 (by decide)).trans (congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_))
    show (1#32 <<< 30) = 1073741824#32
    decide

theorem route_exact (r : Route) : ∃ real versioned row, r.real = ok real ∧ r.versioned = ok versioned ∧ r.index = ok row ∧ Reads r real versioned row := by
  obtain ⟨t1, t2⟩ := tops
  let low : Std.U32 := r.row &&& ~~~ (2147483648#u32 ||| 1073741824#u32)
  refine ⟨_, _, UScalar.cast .Usize low, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · unfold Route.real
    refine (Straight.pass t1 _).trans ?_
    simp only [lift, bind_ok]
    exact congrArg ok (bit r.row 2147483648#u32 31 rfl)
  · unfold Route.versioned
    refine (Straight.pass t2 _).trans ?_
    simp only [lift, bind_ok]
    exact congrArg ok (bit r.row 1073741824#u32 30 rfl)
  · unfold Route.index
    refine (Straight.pass t1 _).trans ((Straight.pass t2 _).trans ?_)
    simp only [lift, bind_ok]
    rfl
  · rw [Std.U32.cast_Usize_val_eq]
    show (r.row.bv &&& 0x3fffffff#32).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 30

/-- What a routed definition is to the table, and its version note. -/
def defines (m : MemberIndex) (archive : Std.Usize) (r : Route) : Definition :=
  ⟨r.confirm, r.len, m, archive, decide (r.row.val / 2 ^ 31 % 2 = 1)⟩
def noted (m : MemberIndex) (r : Route) (v : Versioned) : Prop :=
  r.row.val / 2 ^ 30 % 2 = 1 ∧ v.1 = m ∧ v.2.1.val = r.row.val % 2 ^ 30 ∧ v.2.2 = decide (r.row.val / 2 ^ 31 % 2 = 1)

private theorem next_route {T : Type} (s : Slice T) (k : Nat) :
    core.slice.iter.IteratorSliceIter.next (⟨s, k⟩ : core.slice.iter.Iter T) = ok (s.val[k]?, ⟨s, if k < s.val.length then k + 1 else k⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : k < s.val.length
  · rw [dite_eq_left (show k < s.len.val from h)]
    simp [h]
    rfl
  · rw [dite_eq_right (show ¬ k < s.len.val from h)]
    simp [h]

private theorem unroll_routes (it : core.slice.iter.Iter Route) (s : Shard) (o : ScanOrder) (slots : Slice (Option Metadata)) (m : MemberIndex) (a : Std.Usize) :
    Shard.add_routes_loop it s o slots m a = (do
      let r ← Shard.add_routes_loop.body o m a it s slots
      match r with
      | cont x => Shard.add_routes_loop x.1 x.2.1 o x.2.2 m a
      | done r => ok r) := by
  unfold Shard.add_routes_loop
  rw [loop.eq_def]
  refine congrArg (Shard.add_routes_loop.body o m a it s slots >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- The routed definitions of a member. -/
theorem routes_exact {o : ScanOrder} {ds : List Definition} {vs : List Versioned} {from_ : Std.Usize} {size total : Nat} {s : Shard}
    {slots : Slice (Option Metadata)} {file : Std.Usize} {records : Slice Route} (fits : Fits o from_ size total) (h : Holds o ds vs from_ size s slots)
    (few : vs.length ≤ ds.length) (more : ds.length + records.val.length ≤ total) (upto : Upto o file.val ds) (inside : file.val < o.start.val.length)
    (small : file.val < 2 ^ 32 - 1) :
    ∃ t after m a more, s.add_routes o slots file records = ok (t, after) ∧ number m = file.val ∧ a.val = start o file.val ∧
      Holds o (ds ++ records.val.map (defines m a)) (vs ++ more) from_ size t after ∧ Upto o file.val (ds ++ records.val.map (defines m a)) ∧
      (∀ v ∈ more, ∃ r ∈ records.val, noted m r v) ∧ more.length ≤ records.val.length := by
  obtain ⟨m, newRun, here⟩ := member_new small
  obtain ⟨a, startRun, ea⟩ := NameProviders.start_exact o file inside
  have loop_ : ∀ (rest : List Route) (k : Nat) (ds : List Definition) (vs : List Versioned) (s : Shard) (slots : Slice (Option Metadata)),
      records.val.drop k = rest → Holds o ds vs from_ size s slots → vs.length ≤ ds.length → ds.length + rest.length ≤ total → Upto o file.val ds →
      ∃ t after more, Shard.add_routes_loop ⟨records, k⟩ s o slots m a = ok (t, after) ∧
        Holds o (ds ++ rest.map (defines m a)) (vs ++ more) from_ size t after ∧ Upto o file.val (ds ++ rest.map (defines m a)) ∧
        (∀ v ∈ more, ∃ r ∈ rest, noted m r v) ∧ more.length ≤ rest.length := by
    intro rest
    induction rest with
    | nil =>
      intro k ds vs s slots e h few more upto
      have none_ : records.val[k]? = none := by
        rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.mp e
      refine ⟨s, slots, [], ?_, by simpa using h, by simpa using upto, by simp, Nat.le_refl _⟩
      rw [unroll_routes]
      unfold Shard.add_routes_loop.body
      rw [next_route, none_]
      simp
    | cons r rest ih =>
      intro k ds vs s slots e h few more upto
      have some_ : records.val[k]? = some r := by
        have := congrArg (·[0]?) e; simpa using this
      have lt : k < records.val.length := (List.getElem?_eq_some_iff.mp some_).1
      have e' : records.val.drop (k + 1) = rest := by rw [← List.drop_drop, e]; rfl
      obtain ⟨real, versioned, row, realRun, versionedRun, rowRun, er, ev, ew⟩ := route_exact r
      have ed : (⟨r.confirm, r.len, m, a, real⟩ : Definition) = defines m a r := by rw [defines, er]
      simp only [List.length_cons] at more
      obtain ⟨t, after, run, h', upto'⟩ := step_exact (d := defines m a r) fits h few (by omega) upto inside here ea versioned row
        (fun x => ok (cont ((⟨records, k + 1⟩ : core.slice.iter.Iter Route), x.1, x.2)))
      obtain ⟨u, last, more', run', h'', upto'', from_, few'⟩ := ih (k + 1) _ _ t after e' h' (by cases versioned <;> simp <;> omega) (by simp; omega) upto'
      refine ⟨u, last, (if versioned then [(m, row, real)] else []) ++ more', ?_, ?_, by simpa using upto'', ?_, ?_⟩
      · rw [unroll_routes]
        refine (Straight.pass (x := cont ((⟨records, k + 1⟩ : core.slice.iter.Iter Route), t, after)) ?_ _).trans run'
        unfold Shard.add_routes_loop.body
        rw [next_route, some_, ite_eq_left lt]
        refine (Straight.pass rfl _).trans ?_
        refine (Straight.pass realRun _).trans ((Straight.pass versionedRun _).trans ?_)
        rw [← run, ← ed]
        cases versioned with
        | false => rfl
        | true =>
          simp only [ite_true]
          exact congrArg (· >>= _) (Straight.pass rowRun _)
      · rw [show (defines m a r).member = m from rfl, show (defines m a r).real = real by rw [← ed]] at h''
        simpa using h''
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · cases versioned with
          | false => cases hv
          | true =>
            simp only [ite_true, List.mem_singleton] at hv
            subst hv
            exact ⟨r, by simp, of_decide_eq_true ev.symm, rfl, ew, er⟩
        · obtain ⟨x, hx, n⟩ := from_ v hv
          exact ⟨x, List.mem_cons_of_mem _ hx, n⟩
      · cases versioned <;> simp <;> omega
  obtain ⟨t, after, more_, run, h', upto', from_, few'⟩ := loop_ records.val 0 ds vs s slots rfl h few more upto
  refine ⟨t, after, m, a, more_, ?_, here, ea, h', upto', from_, few'⟩
  unfold Shard.add_routes
  refine (Straight.pass newRun _).trans ((Straight.pass (x := m) rfl _).trans ((Straight.pass startRun _).trans ?_))
  exact (Straight.pass rfl _).trans run

/-! A table of one shard reads the rows themselves. -/

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The definition of one row, and its version note. -/
def define (m : MemberIndex) (a : Std.Usize) (g : GsymMeta) (d : RowDefinition) : Definition := ⟨g.c, g.len, m, a, d.real⟩

/-- What the rows from number `i` on define. `kind` gives the kind of each row. -/
def rows (kind : Nat → Option LazyKind) (lld : Bool) (m : MemberIndex) (a : Std.Usize) : Nat → List GsymMeta → List Definition
  | _, [] => []
  | i, g :: gs => ((said (kind i) g.flags lld).map (define m a g)).toList ++ rows kind lld m a (i + 1) gs

theorem rows_few (kind : Nat → Option LazyKind) (lld : Bool) (m : MemberIndex) (a : Std.Usize) (gs : List GsymMeta) :
    ∀ i, (rows kind lld m a i gs).length ≤ gs.length := by
  induction gs with
  | nil => exact fun _ => Nat.le_refl _
  | cons g gs ih =>
    intro i
    have := ih (i + 1)
    unfold rows
    cases said (kind i) g.flags lld <;> simp <;> omega

private theorem unroll_rows {T : Type _} (inst : core.ops.function.Fn T Std.U64 Unit) (it : core.ops.range.Range Std.Usize) (s : Shard)
    (o : ScanOrder) (slots : Slice (Option Metadata)) (mark : T) (syms : LazyRows (σ := σ)) (gs : Slice GsymMeta) (m : MemberIndex) (a : Std.Usize) (lld : Bool) :
    Shard.add_rows_loop inst it s o slots mark syms gs m a lld = (do
      let r ← Shard.add_rows_loop.body inst o mark syms gs m a lld it s slots
      match r with
      | cont x => Shard.add_rows_loop inst x.1 x.2.1 o x.2.2 mark syms gs m a lld
      | done r => ok r) := by
  unfold Shard.add_rows_loop
  rw [loop.eq_def]
  refine congrArg (Shard.add_rows_loop.body inst o mark syms gs m a lld it s slots >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (none, ⟨lo, hi⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, h]

private theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩) := by
  obtain ⟨⟨a, b⟩, run, rfl, v, rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo, hi⟩ h)
  exact ⟨b.start, v, run⟩

/-- The definitions of a member, read from its rows. -/
theorem rows_exact {T : Type _} (inst : core.ops.function.Fn T Std.U64 Unit) {mark : T} (marks : ∀ h, inst.call mark h = ok ())
    {o : ScanOrder} {ds : List Definition} {vs : List Versioned} {from_ : Std.Usize} {size total : Nat} {s : Shard}
    {slots : Slice (Option Metadata)} {file n : Std.Usize} {syms : LazyRows (σ := σ)} {gs : Slice GsymMeta} {kind : Nat → Option LazyKind}
    (length : LazyRows.len syms = ok n) (kinds : ∀ i : Std.Usize, i.val < min n.val gs.val.length → LazyKind.of syms gs i = ok (kind i.val))
    (fits : Fits o from_ size total) (h : Holds o ds vs from_ size s slots)
    (few : vs.length ≤ ds.length) (more : ds.length + gs.val.length ≤ total) (upto : Upto o file.val ds) (inside : file.val < o.start.val.length)
    (small : file.val < 2 ^ 32 - 1) :
    ∃ t after m a more, s.add_rows inst o slots file (syms, gs) mark = ok (t, after) ∧ number m = file.val ∧ a.val = start o file.val ∧
      (let new := rows kind o.lld m a 0 (gs.val.take n.val)
       Holds o (ds ++ new) (vs ++ more) from_ size t after ∧ Upto o file.val (ds ++ new) ∧ more.length ≤ new.length ∧
        ((∀ g ∈ gs.val, ¬ g.flags.val % 2 = 1) → more = [])) := by
  obtain ⟨m, newRun, here⟩ := member_new small
  obtain ⟨a, startRun, ea⟩ := NameProviders.start_exact o file inside
  let hi : Std.Usize := core.cmp.impls.OrdUsize.min n (Slice.len gs)
  have ehi : hi.val = min n.val gs.val.length := by
    simp [hi]
  have loop_ : ∀ (rest : List GsymMeta) (k : Std.Usize) (ds : List Definition) (vs : List Versioned) (s : Shard) (slots : Slice (Option Metadata)),
      (gs.val.take n.val).drop k.val = rest → Holds o ds vs from_ size s slots → vs.length ≤ ds.length → ds.length + rest.length ≤ total →
      Upto o file.val ds →
      ∃ t after more, Shard.add_rows_loop inst ⟨k, hi⟩ s o slots mark syms gs m a o.lld = ok (t, after) ∧
        Holds o (ds ++ rows kind o.lld m a k.val rest) (vs ++ more) from_ size t after ∧ Upto o file.val (ds ++ rows kind o.lld m a k.val rest) ∧
        more.length ≤ (rows kind o.lld m a k.val rest).length ∧ ((∀ g ∈ rest, ¬ g.flags.val % 2 = 1) → more = []) := by
    intro rest
    induction rest with
    | nil =>
      intro k ds vs s slots e h few more upto
      have := List.drop_eq_nil_iff.mp e
      rw [List.length_take] at this
      refine ⟨s, slots, [], ?_, by simpa [rows] using h, by simpa [rows] using upto, Nat.zero_le _, fun _ => rfl⟩
      rw [unroll_rows]
      unfold Shard.add_rows_loop.body
      rw [next_none k hi (by omega)]
      simp
    | cons g rest ih =>
      intro k ds vs s slots e h few more upto
      have some_ : (gs.val.take n.val)[k.val]? = some g := by
        have := congrArg (·[0]?) e; simpa using this
      have lt := (List.getElem?_eq_some_iff.mp some_).1
      rw [List.length_take] at lt
      obtain ⟨j, ej, next⟩ := next_some k hi (by omega)
      have e' : (gs.val.take n.val).drop j.val = rest := by rw [ej, ← List.drop_drop, e]; rfl
      have get : Slice.index_usize gs k = ok g := by
        obtain ⟨x, run, ex⟩ := Straight.result (Slice.index_usize_spec gs k (by show k.val < gs.val.length; omega))
        have : gs.val[k.val]? = some g := by rw [List.getElem?_take] at some_; simpa [show k.val < n.val by omega] using some_
        rw [run, ex]
        exact congrArg ok ((List.getElem?_eq_some_iff.mp this).2)
      simp only [List.length_cons] at more
      cases is : said (kind k.val) g.flags o.lld with
      | none =>
        obtain ⟨u, last, more', run', h'', upto'', few', plain⟩ := ih j ds vs s slots e' h few (by omega) upto
        have same : rows kind o.lld m a k.val (g :: rest) = rows kind o.lld m a j.val rest := by rw [rows, is, ej]; rfl
        rw [same]
        refine ⟨u, last, more', ?_, h'', upto'', few', fun all => plain fun x hx => all x (List.mem_cons_of_mem _ hx)⟩
        rw [unroll_rows]
        refine (Straight.pass (x := cont ((⟨j, hi⟩ : core.ops.range.Range Std.Usize), s, slots)) ?_ _).trans run'
        unfold Shard.add_rows_loop.body
        rw [next]
        refine (Straight.pass rfl _).trans ((Straight.pass get _).trans ((Straight.pass (kinds k (by omega)) _).trans ?_))
        refine (Straight.pass ((said_exact _ _ _).trans (congrArg ok is)) _).trans rfl
      | some d =>
        obtain ⟨t, after, run, h', upto'⟩ := step_exact (d := define m a g d) fits h few (by omega) upto inside here ea d.versioned k
          (fun x => ok (cont ((⟨j, hi⟩ : core.ops.range.Range Std.Usize), x.1, x.2)))
        obtain ⟨u, last, more', run', h'', upto'', few', plain⟩ := ih j _ _ t after e' h' (by cases d.versioned <;> simp <;> omega) (by simp; omega) upto'
        have same : rows kind o.lld m a k.val (g :: rest) = define m a g d :: rows kind o.lld m a j.val rest := by rw [rows, is, ej]; rfl
        rw [same]
        refine ⟨u, last, (if d.versioned then [(m, k, d.real)] else []) ++ more', ?_, ?_, by simpa using upto'', ?_, fun all => ?_⟩
        · rw [unroll_rows]
          refine (Straight.pass (x := cont ((⟨j, hi⟩ : core.ops.range.Range Std.Usize), t, after)) ?_ _).trans run'
          unfold Shard.add_rows_loop.body
          rw [next]
          refine (Straight.pass rfl _).trans ((Straight.pass get _).trans ((Straight.pass (kinds k (by omega)) _).trans ?_))
          refine (Straight.pass ((said_exact _ _ _).trans (congrArg ok is)) _).trans ?_
          refine (Straight.pass (marks g.h) _).trans ?_
          rw [← run]
          rfl
        · have h3 := h''
          rw [show (define m a g d).member = m from rfl, show (define m a g d).real = d.real from rfl] at h3
          simpa using h3
        · cases d.versioned <;> simp <;> omega
        · have no : d.versioned = false := by
            have odd := all g (by simp)
            unfold said at is
            split at is <;> simp at is <;> rw [← is] <;> simp <;> omega
          rw [no, plain fun x hx => all x (List.mem_cons_of_mem _ hx)]
          rfl
  obtain ⟨t, after, more_, run, h', upto', few', plain⟩ := loop_ (gs.val.take n.val) 0#usize ds vs s slots rfl h few (by
    rw [List.length_take]; omega) upto
  refine ⟨t, after, m, a, more_, ?_, here, ea, h', upto', few', fun all => plain fun g hg => all g (List.mem_of_mem_take hg)⟩
  unfold Shard.add_rows
  refine (Straight.pass newRun _).trans ((Straight.pass (x := m) rfl _).trans ((Straight.pass startRun _).trans ?_))
  refine (Straight.pass (x := o.lld) rfl _).trans ((Straight.pass length _).trans ?_)
  exact (Straight.pass (x := hi) rfl _).trans run

#print axioms routes_exact
#print axioms rows_exact
end NameMember
