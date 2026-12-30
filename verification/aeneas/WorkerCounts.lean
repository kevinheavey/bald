import WorkerNumbers

/-! The worker and partition counts of wasm-ld. The linker reads `--threads` in the radix that its prefix selects. ThinLTO
reads the same operand in decimal, unless `--thinlto-jobs` gives another. -/
open Aeneas Aeneas.Std Result core.num.radix core.num.decimal
open bald_lld_lto_options CliNumeric
namespace WorkerCounts
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev code := WorkerNumbers.code

/-- The decimal value of a nonempty run of digits. -/
abbrev decimal : List Nat → Option Nat := WorkerNumbers.number 10

/-- A decimal with an optional minus sign. -/
def signed : List Nat → Option Int
  | 45 :: digits => (decimal digits).map fun n => -(n : Int)
  | digits => (decimal digits).map fun n => (n : Int)

theorem digit_sign : ¬ digit 43 < 10 ∧ ¬ digit 45 < 10 := by decide

theorem plus_lead (s : Str) :
    core.str.Str.starts_with core.str.pattern.PatternChar s '+' = ok (decide ((code s).head? = some 43)) := by
  have plus : core.str.pattern.character '+' = [43#u8] := by decide +kernel
  rw [CliText.startsChar,plus]
  congr 1
  cases h : Slice.val s with
  | nil => simp [WorkerNumbers.code,CliText.bytes,h]
  | cons x xs =>
    have same : x = 43#u8 ↔ x.val = 43 := UScalar.eq_equiv _ _
    apply Bool.eq_iff_iff.mpr
    by_cases hx : x = 43#u8
    · subst x; simp [List.isPrefixOf,WorkerNumbers.code,CliText.bytes,h]
    · simp [List.isPrefixOf,WorkerNumbers.code,CliText.bytes,h,Ne.symm hx,mt same.mpr hx]

def narrow (n : Nat) : Option Std.U32 := if h : n < 2^32 then some (UScalar.ofNatCore n h) else none

theorem narrow_eq (n : Option Nat) (w : Std.U32) : n.bind narrow = some w ↔ n = some w.val := by
  cases n with
  | none => simp
  | some n =>
    simp only [Option.bind_some,narrow,Option.some.injEq]
    split
    · rw [Option.some.injEq,UScalar.eq_equiv,UScalar.ofNatCore_val_eq]
    · have : w.val < 2^32 := w.bv.isLt
      simp; omega

theorem decimal_jobs_exact (s : Str) : decimal_jobs s = ok ((decimal (code s)).bind narrow) := by
  unfold decimal_jobs
  rw [plus_lead]
  simp only [bind_ok,bind_tc_ok,decide_eq_true_eq]
  split
  · rename_i lead
    cases h : code s with
    | nil => simp [h] at lead
    | cons b bs =>
      obtain rfl : b = 43 := by simpa [h] using lead
      simp [decimal,WorkerNumbers.number,value,digit_sign.1]
  · rename_i lead
    simp only [core.str.Str.parse,core.num.FromStrU32.from_str,bind_ok,bind_tc_ok,core.result.Result.ok,ok.injEq]
    have same : (match unsigned .U32 s with | .Ok n => some n | .Err _ => none) = (decimal (code s)).bind narrow := by
      apply Option.ext
      intro w
      rw [narrow_eq]
      have key := unsigned_ok .U32 s w
      have split_ : split false (code s) = if (code s).isEmpty then .Err ⟨.Empty⟩ else .Ok (false,code s) := by
        cases h : code s with
        | nil => rfl
        | cons b bs => simp [split,show b ≠ 43 by simpa [h] using lead]
      change _ ↔ ∃ bs, split false (code s) = .Ok (false,bs) ∧ value 10 0 bs = some w.val at key
      rw [split_] at key
      have key : unsigned .U32 s = .Ok w ↔ decimal (code s) = some w.val := by
        rw [key,decimal,WorkerNumbers.number]
        cases (code s).isEmpty <;> simp
      rw [← key]
      cases unsigned .U32 s <;> simp
    rw [← same]
    cases unsigned .U32 s <;> rfl

/-- What an operand asks of ThinLTO. -/
inductive Want where
  | inherit | backend | all | count (n : Nat)
  deriving DecidableEq

def want : wasm.Jobs → Want
  | .Inherit => .inherit
  | .BackendDefault => .backend
  | .All => .all
  | .Count n => .count n.inner.val.val

/-- An empty operand and zero both ask for LLVM's default. -/
def request (word : Str) : Option Want :=
  if word = toStr "" then some .backend
  else if word = toStr "all" then some .all
  else match (decimal (code word)).bind narrow with
    | some n => some (if n.val = 0 then .backend else .count n.val)
    | none => none

def jobs (threads own : Option Str) : Except Str Want :=
  match own.or threads with
  | none => .ok .inherit
  | some word => match request word with
    | some w => .ok w
    | none => .error word

def outcome {α β ε : Type} (f : α → β) : core.result.Result α ε → Except ε β
  | .Ok a => .ok (f a)
  | .Err e => .error e

theorem thin_exact (r : wasm.Requests) :
    ∃ result, wasm.Requests.thin_jobs r = ok result ∧ outcome want result = jobs r.threads r.jobs := by
  obtain ⟨threads,own,_⟩ := r
  unfold wasm.Requests.thin_jobs jobs
  have pick : core.option.Option.or own threads = ok (own.or threads) := by cases own <;> rfl
  simp only [pick,bind_ok,bind_tc_ok]
  cases own.or threads with
  | none => exact ⟨_,rfl,rfl⟩
  | some word =>
    simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,decimal_jobs_exact,request]
    by_cases empty : word = toStr ""
    · simp [empty,outcome,want]
    by_cases all : word = toStr "all"
    · simp only [ite_eq_right empty,ite_eq_left all]; exact ⟨_,rfl,rfl⟩
    simp only [ite_eq_right empty,ite_eq_right all]
    cases (decimal (code word)).bind narrow with
    | none =>
      refine ⟨.Err word,?_,rfl⟩
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some n =>
      by_cases zero : n.val = 0
      · simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,zero,core.option.Option.map_or,outcome,want]
      · simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,zero,core.option.Option.map_or,
          P.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerJobs.call_once,wasm.Jobs.Count.constructor,outcome,want]

theorem narrow_word (x : Std.U64) : (do
    let r ← core.convert.num.TryFromU32U64.try_from x
    core.result.Result.ok r) = ok (narrow x.val) := by
  simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,narrow]
  by_cases h : x.val < 2^32
  · have small : x.val ≤ UScalar.max .U32 := by simp [UScalar.max,U32.max_eq]; omega
    rw [ite_eq_left small]
    simp only [bind_ok,bind_tc_ok,core.result.Result.ok,h,↓reduceDIte]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by simpa using h)
  · have large : ¬ x.val ≤ UScalar.max .U32 := by simp [UScalar.max,U32.max_eq]; omega
    rw [ite_eq_right large]
    simpa [core.result.Result.ok] using Nat.le_of_not_lt h

/-- The count that the linker reads, and the first bound that it breaks. -/
def linker (limit : Nat) (word : Str) : Except wasm.ThreadError (Option Nat) :=
  match WorkerNumbers.number (CliDriver.radix (code word)).1 (CliDriver.radix (code word)).2 with
  | none => .error (.Invalid word)
  | some n =>
    if n = 0 ∨ 2^32 ≤ n then .error (.Invalid word) else if limit < n then .error (.AboveLimit word) else .ok (some n)

theorem linker_exact (limit : Std.Usize) (r : wasm.Requests) (text : ∀ word, r.threads = some word → AsciiEdges word) :
    ∃ result, wasm.Requests.linker_workers limit r = ok result ∧
      outcome (Option.map (·.val)) result = match r.threads with
        | none => .ok none
        | some word => linker limit.val word := by
  obtain ⟨threads,_,_⟩ := r
  unfold wasm.Requests.linker_workers
  cases threads with
  | none => exact ⟨_,rfl,rfl⟩
  | some word =>
    have read := WorkerNumbers.unsigned word 0#u32 (text word rfl) (.inl rfl)
    simp only [read,WorkerNumbers.input,bind_ok,bind_tc_ok,linker]
    simp only [show ((0#u32 : Std.U32).val = 0) = True by simp,ite_true]
    cases WorkerNumbers.number (CliDriver.radix (code word)).1 (CliDriver.radix (code word)).2 with
    | none =>
      refine ⟨.Err (.Invalid word),?_,rfl⟩
      simp [core.option.Option.and_then,core.option.Option.filter,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some n =>
      have over (h : ¬ n < 2^32) : (Except.error (.Invalid word) : Except wasm.ThreadError (Option Nat)) =
          if n = 0 ∨ 2^32 ≤ n then .error (.Invalid word) else if limit.val < n then .error (.AboveLimit word)
            else .ok (some n) := by rw [ite_eq_left (.inr (Nat.le_of_not_lt h))]
      by_cases h64 : n < 2^64
      · simp only [Option.bind_some,WorkerNumbers.wide,h64,↓reduceDIte,core.option.Option.and_then,
          wasm.Requests.linker_workers.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once,narrow_word,
          UScalar.ofNatCore_val_eq,bind_ok,bind_tc_ok]
        by_cases h32 : n < 2^32
        · have value : (UScalar.ofNatCore n h32 : Std.U32).val = n := UScalar.ofNatCore_val_eq _
          simp only [narrow,h32,↓reduceDIte]
          generalize (UScalar.ofNatCore n h32 : Std.U32) = w at value
          have wide_ : (UScalar.cast .Usize w).val = n := by
            rw [UScalar.cast_val_eq,value]
            apply Nat.mod_eq_of_lt
            have : (2:Nat)^32 ≤ 2^UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
              rcases System.Platform.numBits_eq with h | h <;> simp [h])
            omega
          simp only [core.option.Option.filter,bind_ok,bind_tc_ok,
            wasm.Requests.linker_workers.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once]
          by_cases zero : n = 0
          · refine ⟨.Err (.Invalid word),?_,by rw [ite_eq_left (.inl zero)]; rfl⟩
            have : w = 0#u32 := UScalar.eq_of_val_eq (by simp [value,zero])
            simp [this,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          · have ne : w ≠ 0#u32 := fun e => zero (by rw [← value,e]; rfl)
            have ne' : (w != 0#u32) = true := by simpa using ne
            rw [ite_eq_right (by omega : ¬ (n = 0 ∨ 2^32 ≤ n))]
            simp only [ne',ite_true,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok,bind_tc_ok,
              decide_eq_true_eq,
              gt_iff_lt,UScalar.lt_equiv,wide_]
            by_cases above : limit.val < n
            · exact ⟨.Err (.AboveLimit word),by simp [above],by rw [ite_eq_left above]; rfl⟩
            · exact ⟨.Ok (some (UScalar.cast .Usize w)),by simp [above],by rw [ite_eq_right above]; simp [outcome,wide_]⟩
        · refine ⟨.Err (.Invalid word),?_,over h32⟩
          simp only [narrow,h32,↓reduceDIte]
          simp [core.option.Option.filter,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · refine ⟨.Err (.Invalid word),?_,over (by omega)⟩
        have none_ : WorkerNumbers.wide n = none := dite_eq_right h64
        simp [none_,core.option.Option.and_then,core.option.Option.filter,core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A partition count keeps the low 32 bits of a signed decimal, up to 1024. -/
def limited (word : Str) : Option Nat :=
  (signed (code word)).bind fun z => if -2^63 ≤ z ∧ z < 2^63 then some (min (z % 2^32).toNat 1024) else none

theorem low_bits (z : Std.I64) : ∃ n, bounded_partitions z = ok n ∧ n.val = min (z.val % 2^32).toNat 1024 := by
  refine ⟨core.cmp.impls.OrdU32.min (IScalar.hcast .U32 z) MAX_LTO_PARTITIONS,by simp [bounded_partitions,lift],?_⟩
  have low : ((IScalar.hcast .U32 z).val : Int) = z.val % 2^32 := by
    rw [IScalar.hcast_val_eq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [← low]
  simp only [core.cmp.impls.OrdU32.min,MAX_LTO_PARTITIONS,Int.toNat_natCast]
  split <;> rename_i h <;> simp only [UScalar.lt_equiv,UScalar.le_equiv] at h <;> simp at h ⊢ <;> omega

theorem signed_exact (s : Str) (lead : (code s).head? ≠ some 43) (v : Std.I64) :
    core.num.decimal.signed .I64 s = .Ok v ↔ signed (code s) = some v.val := by
  have key := signed_ok .I64 s v
  change _ ↔ ∃ neg bs n, split true (code s) = .Ok (neg,bs) ∧ value 10 0 bs = some n ∧
    v.val = (if neg then -(n : Int) else n) at key
  rw [key]
  cases h : code s with
  | nil => simp [split,signed,decimal,WorkerNumbers.number]
  | cons b bs =>
    have plus : b ≠ 43 := by simpa [h] using lead
    by_cases minus : b = 45
    · subst minus
      cases bs with
      | nil => simp [split,signed,decimal,WorkerNumbers.number]
      | cons c cs =>
        simp [split,signed,decimal,WorkerNumbers.number]
        generalize value 10 0 (c :: cs) = o
        cases o <;> simp [eq_comm]
    · simp [split,signed,decimal,WorkerNumbers.number,plus,minus]
      generalize value 10 0 (b :: bs) = o
      cases o <;> simp [eq_comm]

theorem read_exact (word : Str) :
    ∃ count, read_partitions word = ok count ∧ count.map (·.val) = limited word := by
  unfold read_partitions
  rw [plus_lead]
  simp only [bind_ok,bind_tc_ok,decide_eq_true_eq]
  split
  · rename_i lead
    refine ⟨none,rfl,?_⟩
    cases h : code word with
    | nil => simp [h] at lead
    | cons b bs =>
      obtain rfl : b = 43 := by simpa [h] using lead
      simp [limited,h,signed,decimal,WorkerNumbers.number,value,digit_sign.1]
  · rename_i lead
    have key := signed_exact word lead
    simp only [core.str.Str.parse,core.num.FromStrI64.from_str,bind_ok,bind_tc_ok]
    cases h : core.num.decimal.signed .I64 word with
    | Ok z =>
      obtain ⟨n,low,is⟩ := low_bits z
      have within := z.hBounds
      refine ⟨some n,?_,?_⟩
      · simp [core.result.Result.ok,core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleI64U32.call_once,low]
      · rw [limited,(key z).mp h]
        simp only [Option.bind_some,Option.map_some,is]
        rw [ite_eq_left]
        simpa using within
    | Err e =>
      refine ⟨none,by simp [core.result.Result.ok,core.option.Option.map],?_⟩
      unfold limited
      cases found : signed (code word) with
      | none => rfl
      | some z =>
        simp only [Option.bind_some,Option.map_none]
        rw [ite_eq_right]
        intro within
        have := (key (IScalar.ofIntCore z (by simpa using within))).mpr (by rw [found]; simp)
        rw [h] at this
        cases this

theorem partitions_exact (r : wasm.Requests) :
    ∃ result, wasm.Requests.partition_count r = ok result ∧
      outcome (Option.map (·.val)) result = match r.partitions with
        | none => .ok none
        | some word => match limited word with
          | some n => .ok (some n)
          | none => .error word := by
  unfold wasm.Requests.partition_count
  cases r.partitions with
  | none => exact ⟨_,rfl,rfl⟩
  | some word =>
    obtain ⟨count,read,is⟩ := read_exact word
    simp only [read,bind_ok,bind_tc_ok,← is]
    cases count <;> exact ⟨_,rfl,rfl⟩

/-- A link needs a positive partition count and a job count that ThinLTO can read. -/
theorem backend_exact (r : wasm.Requests) (partitions : wasm.Partitions) :
    ∃ result, wasm.Requests.backend r partitions = ok result ∧
      outcome (fun b => (b.partitions.map fun n => n.inner.val.val,want b.jobs)) result =
        match partitions.map (·.val), jobs r.threads r.jobs with
        | some 0, .ok _ => .error (.ZeroPartitions none)
        | some 0, .error word => .error (.ZeroPartitions (some word))
        | _, .error word => .error (.InvalidJobs word)
        | count, .ok w => .ok (count,w) := by
  obtain ⟨result,thin,is⟩ := thin_exact r
  unfold wasm.Requests.backend
  simp only [thin,bind_ok,bind_tc_ok,← is]
  cases partitions with
  | none => cases result <;> simp [outcome]
  | some n =>
    by_cases zero : n.val = 0
    · cases result <;> simp [outcome,zero,core.result.Result.err]
    · cases result <;> simp [outcome,zero]

/-- The workers of a request. Only `all` asks how many the machine has. -/
theorem workers_exact {F : Type} (available : core.ops.function.FnOnce F Unit Std.Usize) (j : wasm.Jobs) (inherited : Std.Usize)
    (f : F) :
    match want j with
    | .inherit => wasm.Jobs.workers available j inherited f = ok inherited
    | .backend => wasm.Jobs.workers available j inherited f = ok 0#usize
    | .all => wasm.Jobs.workers available j inherited f = available.call_once f ()
    | .count n => ∃ w, wasm.Jobs.workers available j inherited f = ok w ∧ w.val = n := by
  cases j with
  | Count n =>
    simp [wasm.Jobs.workers,want]
  | _ => rfl

/-- `--threads=0x8` where 16 are allowed -/
theorem linker_example (r : wasm.Requests) : ∃ result, wasm.Requests.linker_workers 16#usize {r with threads := some (toStr "0x8")} = ok result ∧
    outcome (Option.map (·.val)) result = .ok (some 8) := by
  obtain ⟨result,run,is⟩ := linker_exact 16#usize {r with threads := some (toStr "0x8")} (by rintro _ ⟨⟩; exact ascii_edges _ _)
  have eight : linker 16 (toStr "0x8") = .ok (some 8) := by
    have n : WorkerNumbers.number (CliDriver.radix (code (toStr "0x8"))).1 (CliDriver.radix (code (toStr "0x8"))).2 = some 8 := by decide +kernel
    simp [linker,n]
  exact ⟨result,run,is.trans eight⟩

#print axioms linker_exact
#print axioms partitions_exact
#print axioms backend_exact
#print axioms workers_exact
#print axioms linker_example
end WorkerCounts
