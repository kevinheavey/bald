import ArgsParseB
import CliByteBoundary

/-! The `-z` words that ask the loader for something. Any run of them ends in the flags that each word adds, and in the last
word on each choice. No word touches another request. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_b
open bald_args_values bald_args_state
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The words that only set a bit of `DT_FLAGS_1`. -/
inductive Flag where
  | global | globalaudit | initfirst | interpose | loadfltr | nodefaultlib | nodelete | nodlopen | nodump | origin

inductive Request where
  | flag (which : Flag)
  /-- `unique` and `nounique` -/
  | unique (on : Bool)
  /-- `execstack-if-needed` -/
  | ifNeeded
  /-- `nognustack` -/
  | noHeader
  /-- `stack-size=` -/
  | size (bytes : Std.U64)

def Flag.word : Flag → Str
  | .global => toStr "global"
  | .globalaudit => toStr "globalaudit"
  | .initfirst => toStr "initfirst"
  | .interpose => toStr "interpose"
  | .loadfltr => toStr "loadfltr"
  | .nodefaultlib => toStr "nodefaultlib"
  | .nodelete => toStr "nodelete"
  | .nodlopen => toStr "nodlopen"
  | .nodump => toStr "nodump"
  | .origin => toStr "origin"

/-- The bit in the ABI. -/
def Flag.bit : Flag → Std.U64
  | .global => 0x2#u64
  | .globalaudit => 0x1000000#u64
  | .initfirst => 0x20#u64
  | .interpose => 0x400#u64
  | .loadfltr => 0x10#u64
  | .nodefaultlib => 0x800#u64
  | .nodelete => 0x8#u64
  | .nodlopen => 0x40#u64
  | .nodump => 0x1000#u64
  | .origin => 0x80#u64

/-- The number after `stack-size=`, by the reader of LLD or of GNU ld. -/
def number (lld : Bool) (kw : Str) : Result (Option Std.U64) :=
  let text := kw.dropBytes 11
  if lld then bald_args_spelling.numbers.llvm_unsigned text 0#u32 else bald_args_spelling.numbers.gnu_unsigned text

def Sized (kw : Str) : Prop := Slice.val (toStr "stack-size=") <+: Slice.val kw

/-- Which word makes a request. -/
def Spells (lld : Bool) (kw : Str) : Request → Prop
  | .flag f => kw = f.word
  | .unique on => kw = if on then toStr "unique" else toStr "nounique"
  | .ifNeeded => kw = toStr "execstack-if-needed"
  | .noHeader => kw = toStr "nognustack"
  | .size bytes => Sized kw ∧ number lld kw = ok (some bytes) ∧ (lld ∨ bytes.val < 2^63)

/-- The last value that some request gives, or the old one. -/
def last {α : Type} (value : Request → Option α) (requests : List Request) (old : α) : α :=
  (requests.filterMap value).getLast?.getD old

def Request.omits : Request → Option Bool | .noHeader => some true | _ => none
def Request.bytes : Request → Option (Option Std.U64) | .size n => some (some n) | _ => none
def Request.isIfNeeded : Request → Bool | .ifNeeded => true | _ => false
def Request.bits : Request → Std.U64 | .flag f => f.bit | _ => 0#u64
/-- Old loaders look for `$ORIGIN` in `DT_FLAGS`. -/
def Request.oldBits : Request → Std.U64 | .flag .origin => 1#u64 | _ => 0#u64
def Request.once : Request → Option Bool | .unique on => some on | _ => none

def join (value : Request → Std.U64) (requests : List Request) (old : Std.U64) : Std.U64 :=
  (requests.map value).foldl (· ||| ·) old

/-- `DF_GNU_1_UNIQUE` is the lowest bit. -/
def once (requests : List Request) (old : Std.U64) : Std.U64 :=
  match last (fun r => r.once.map some) requests none with
  | none => old
  | some true => old ||| 1#u64
  | some false => old &&& ~~~1#u64

def after (z : ZOptions) (requests : List Request) : ZOptions :=
  { z with
    flags := { z.flags with
      dt_flags_1 := join Request.bits requests z.flags.dt_flags_1
      dt_flags := join Request.oldBits requests z.flags.dt_flags
      gnu_flags_1 := once requests z.flags.gnu_flags_1
      stack_size := last Request.bytes requests z.flags.stack_size
      nognustack := last Request.omits requests z.flags.nognustack
      execstack_if_needed := z.flags.execstack_if_needed || requests.any Request.isIfNeeded } }

theorem other (kw : Str) (sized : Sized kw) (word : String) (h : word.toByteArray.size ≤ Std.U32.max)
    (differs : (Slice.val (toStr "stack-size=")).isPrefixOf (Slice.val (toStr word h)) = false) : kw ≠ toStr word h := by
  rintro rfl
  rw [List.isPrefixOf_iff_prefix.mpr sized] at differs
  cases differs

theorem stripped (kw : Str) (sized : Sized kw) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr kw (toStr "stack-size=") = ok (some (kw.dropBytes 11)) := by
  have size : (Slice.val (toStr "stack-size=")).length = 11 := by decide +kernel
  simp [core.str.Str.strip_prefix,core.str.pattern.width,List.isPrefixOf_iff_prefix.mpr sized,size]

private theorem or_zero (x : Std.U64) : x ||| 0#u64 = x := by
  apply UScalar.eq_of_val_eq; simp

private theorem stack_size_exact (lld : Bool) (kw : Str) (found : Option Std.U64) (read : number lld kw = ok found) :
    bald_args_z_loader.stack_size (kw.dropBytes 11) lld = ok (found.filter fun n => lld || decide (n.val < 2^63)) := by
  have limit (n : Std.U64) : (n ≤ (IScalar.hcast .U64 core.num.I64.MAX : Std.U64)) ↔ n.val < 2^63 := by
    have top : (IScalar.hcast .U64 core.num.I64.MAX : Std.U64).val = 2^63-1 := by decide +kernel
    rw [UScalar.le_equiv,top]; omega
  cases lld <;> simp only [number,Bool.false_eq_true,ite_true,ite_false] at read <;>
    simp only [bald_args_z_loader.stack_size,read,Bool.false_eq_true,ite_true,ite_false,bind_ok,Bool.true_or,Bool.false_or]
  · cases found with
    | none => rfl
    | some n =>
      simp only [core.option.Option.filter,bald_args_z_loader.stack_size.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool,
        bald_args_z_loader.stack_size.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once,lift,bind_ok,limit,Option.filter]
  · cases found <;> rfl

/-- A size is refused exactly when it is not a number, or when GNU ld would read a negative one. -/
theorem size_exact (z : ZOptions) (lld : Bool) (kw : Str) (sized : Sized kw) (found : Option Std.U64)
    (read : number lld kw = ok found) :
    bald_args_z_loader.request kw z lld = ok (match found.filter (fun n => lld || decide (n.val < 2^63)) with
      | some n => (.Ok true,{ z with flags := { z.flags with stack_size := some n } })
      | none => (.Err (),z)) := by
  have no := other kw sized
  simp (disch := decide +kernel) only [bald_args_z_loader.request,bald_args_z_loader.flag,no,core.str.traits.PartialEqStr.eq,decide_false,bind_ok,
    Bool.false_eq_true,ite_false,stripped kw sized,stack_size_exact lld kw found read]
  cases found.filter fun n => lld || decide (n.val < 2^63) <;>
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- One word does what its request says. -/
theorem request_exact (z : ZOptions) (lld : Bool) (kw : Str) (request : Request) (spelled : Spells lld kw request) :
    bald_args_z_loader.request kw z lld = ok (.Ok true,after z [request]) := by
  rcases request with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _) | _ | _ | bytes
  case size =>
    obtain ⟨sized,read,small⟩ := spelled
    rw [size_exact z lld kw sized _ read]
    simp only [Option.filter,show (lld || decide (bytes.val < 2^63)) = true by simpa using small,ite_true]
    simp [after,last,join,once,Request.omits,Request.bytes,
      Request.isIfNeeded,Request.bits,Request.oldBits,Request.once,or_zero]
  all_goals
    simp only [Spells,Flag.word,ite_true,Bool.false_eq_true,ite_false] at spelled
    subst spelled
    simp [bald_args_z_loader.request,bald_args_z_loader.flag,CliNumeric.identical,lift,after,last,join,once,Request.omits,Request.bytes,
      Request.isIfNeeded,Request.bits,Request.oldBits,Request.once,or_zero,Flag.bit,
      bald_elf_types.DF_ORIGIN,bald_elf_types.DF_1_GLOBAL,bald_elf_types.DF_1_INITFIRST,bald_elf_types.DF_1_INTERPOSE,
      bald_elf_types.DF_1_LOADFLTR,bald_elf_types.DF_1_NODEFLIB,bald_elf_types.DF_1_NODELETE,bald_elf_types.DF_1_NODUMP,
      bald_elf_types.DF_1_NOOPEN,bald_elf_types.DF_1_ORIGIN]

/-- Read words one after another. -/
def read (lld : Bool) (z : ZOptions) (kw : Str) : Result ZOptions := do
  let (answer,z) ← bald_args_z_loader.request kw z lld
  match answer with
  | .Ok true => ok z
  | _ => fail .panic

private theorem once_append (requests : List Request) (request : Request) (old : Std.U64) :
    once (requests ++ [request]) old = once [request] (once requests old) := by
  have masks (x : Std.U64) : ((x ||| 1#u64) ||| 1#u64 = x ||| 1#u64) ∧ ((x ||| 1#u64) &&& ~~~1#u64 = x &&& ~~~1#u64) ∧
      ((x &&& ~~~1#u64) ||| 1#u64 = x ||| 1#u64) ∧ ((x &&& ~~~1#u64) &&& ~~~1#u64 = x &&& ~~~1#u64) := by
    have bits (x m : BitVec 64) : ((x ||| m) ||| m = x ||| m) ∧ ((x ||| m) &&& ~~~m = x &&& ~~~m) ∧
        ((x &&& ~~~m) ||| m = x ||| m) ∧ ((x &&& ~~~m) &&& ~~~m = x &&& ~~~m) := by
      refine ⟨?_,?_,?_,?_⟩ <;> ext i h <;> cases a : x[i] <;> cases b : m[i] <;> simp [a,b]
    obtain ⟨a,b,c,d⟩ := bits x.bv (1#u64 : Std.U64).bv
    exact ⟨(UScalar.eq_equiv_bv_eq _ _).mpr a,(UScalar.eq_equiv_bv_eq _ _).mpr b,
      (UScalar.eq_equiv_bv_eq _ _).mpr c,(UScalar.eq_equiv_bv_eq _ _).mpr d⟩
  cases h : request.once with
  | none => simp [once,last,List.filterMap_append,h]
  | some on =>
    simp only [once,last,List.filterMap_append,List.filterMap_cons,h,Option.map_some,List.filterMap_nil,
      List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some]
    cases ((requests.filterMap fun r => r.once.map some).getLast?.getD none) with
    | none => rfl
    | some was => have m := masks old; cases on <;> cases was <;> simp only [m]

/-- Any run of these words, over any earlier requests. -/
theorem history (lld : Bool) (z : ZOptions) (words : List (Str × Request)) (spelled : ∀ w ∈ words, Spells lld w.1 w.2) :
    (words.map Prod.fst).foldlM (read lld) z = ok (after z (words.map Prod.snd)) := by
  induction words using List.reverseRecOn with
  | nil => simp [after,last,join,once]; rfl
  | append_singleton words word ih =>
    rw [List.map_append,List.foldlM_append,ih fun w at_w => spelled w (by simp [at_w])]
    simp only [List.map_cons,List.map_nil,List.foldlM_cons,List.foldlM_nil,bind_ok,bind_tc_ok,read,
      request_exact _ lld word.1 word.2 (spelled word (by simp)),List.map_append]
    have grown {α : Type} (value : Request → Option α) (requests : List Request) (request : Request) (old : α) :
        last value (requests ++ [request]) old = last value [request] (last value requests old) := by
      cases h : value request <;> simp [last,List.filterMap_append,h]
    simp only [after,grown,once_append,join,List.map_append,List.foldl_append,List.any_append,Bool.or_assoc]
    simp [pure]

/-- The words that only GNU ld acts on. -/
def gnuOnly : Request → Bool
  | .flag .globalaudit | .flag .loadfltr | .flag .nodump
  | .unique _ | .ifNeeded => true
  | _ => false

private theorem apart (word start : String) (h : word.toByteArray.size ≤ Std.U32.max) (hs : start.toByteArray.size ≤ Std.U32.max)
    (differs : (Slice.val (toStr start hs)).isPrefixOf (Slice.val (toStr word h)) = false) :
    core.str.Str.starts_with core.str.pattern.PatternStr (toStr word h) (toStr start hs) = ok false := by
  simp [core.str.Str.starts_with,core.str.pattern.width,differs]

theorem ignored (lld : Bool) (kw : Str) (request : Request) (spelled : Spells lld kw request) :
    lld_ignores_z kw = ok (gnuOnly request) := by
  rcases request with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _) | _ | _ | bytes
  case size =>
    have no := other kw spelled.1
    have starts (word : String) (h : word.toByteArray.size ≤ Std.U32.max)
        (differs : (Slice.val (toStr word h)).isPrefixOf (Slice.val (toStr "stack-size=")) = false)
        (longer : (Slice.val (toStr "stack-size=")).isPrefixOf (Slice.val (toStr word h)) = false) :
        core.str.Str.starts_with core.str.pattern.PatternStr kw (toStr word h) = ok false := by
      have not : (Slice.val (toStr word h)).isPrefixOf (Slice.val kw) = false := by
        by_contra yes
        rcases List.prefix_or_prefix_of_prefix (List.isPrefixOf_iff_prefix.mp (by simpa using yes)) spelled.1 with one | one
        · rw [List.isPrefixOf_iff_prefix.mpr one] at differs; cases differs
        · rw [List.isPrefixOf_iff_prefix.mpr one] at longer; cases longer
      simp [core.str.Str.starts_with,core.str.pattern.width,not]
    simp (disch := decide +kernel) only [lld_ignores_z,no,core.str.traits.PartialEqStr.eq,decide_false,bind_ok,
      Bool.false_eq_true,ite_false,starts,gnuOnly]
  all_goals
    simp only [Spells,Flag.word,ite_true,Bool.false_eq_true,ite_false] at spelled
    subst spelled
    simp (disch := decide +kernel) [lld_ignores_z,CliNumeric.identical,gnuOnly,apart]

/-- An explicitly executable stack wins. Otherwise `execstack-if-needed` leaves the choice to the inputs. -/
theorem stack_choice (z : ZOptions) : bald_args_z_loader.stack_permission z = ok (
    if z.execstack = some true then some true
    else if z.flags.execstack_if_needed then none else z.execstack) := by
  rcases h : z.execstack with _ | _ | _ <;> cases asked : z.flags.execstack_if_needed <;>
    simp [bald_args_z_loader.stack_permission,core.cmp.impls.PartialEqBool.eq,h,asked]

end bald_args_parse_b

-- Outside of the variables above.
namespace bald_args_parse_b
open bald_args_values bald_args_state

/-- Both readers know `0x1000`. -/
local instance : Foreign Unit where
  function0 word := ok (if word = toStr "0x1000" then some 4096#u64 else none)
  function1 word _ := ok (if word = toStr "0x1000" then some 4096#u64 else none)

/-- `-z origin -z unique -z stack-size=0x1000 -z nognustack` -/
def example_words : List (Str × Request) := [(toStr "origin",.flag .origin),(toStr "unique",.unique true),
  (toStr "stack-size=0x1000",.size 4096#u64),(toStr "nognustack",.noHeader)]

theorem example_spelled : ∀ w ∈ example_words, Spells false w.1 w.2 := by
  simp only [example_words,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨rfl,rfl,⟨List.isPrefixOf_iff_prefix.mp (by decide +kernel),?_,by simp⟩,rfl⟩
  have rest : (toStr "stack-size=0x1000").dropBytes 11 = toStr "0x1000" := by decide +kernel
  unfold number
  rw [rest]
  exact congrArg ok (ite_eq_left rfl)

theorem history_example (z : ZOptions) : (example_words.map Prod.fst).foldlM (read false) z = ok (after z (example_words.map Prod.snd)) :=
  history false z _ example_spelled

theorem ignored_example : lld_ignores_z (toStr "nodump") = ok true := ignored false _ (.flag .nodump) rfl

#print axioms size_exact
#print axioms history
#print axioms ignored
#print axioms stack_choice
#print axioms history_example
#print axioms ignored_example
end bald_args_parse_b
