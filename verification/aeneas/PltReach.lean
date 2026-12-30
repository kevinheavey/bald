import OutputDynTables
import PltWriter
import IteratorStream
import LoopRounds
import PartialLoop
import ParseRun

/-! The check that all code of the PLT of x86-64 reaches the words of `.got.plt` (`check_x86_64_reach` in `bald-output-dyn-tables`). Bald refuses a link if it fails. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_tables
open PartialLoop (bound)
open ParseRun (same)
namespace PltReach
-- Each overflow mode uses one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
abbrev Section := bald_layout_merge_types.OutputSection

/-- The distances from both ends of the code to both ends of the words fit in 32 bits. -/
def Fits (code words : Section) : Prop := code.addr.val+code.size.val ≤ words.addr.val+2^31 ∧ words.addr.val+words.size.val < code.addr.val+2^31

/-- One step of a run whose result is known. -/
theorem then_ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (g : f a = y) : (do let z ← x; f z) = y := by rw [h,bind_ok]; exact g

theorem plus (x y : Std.I128) (lo : -2^127 ≤ x.val+y.val) (hi : x.val+y.val < 2^127) :
    ∃ z, x+y = ok z ∧ Std.I128.wrapping_add x y = z ∧ z.val = x.val+y.val := by
  have lo' : IScalar.min .I128 ≤ x.val+y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val+y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int)^127-1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.add_spec lo' hi')
  have made := Straight.addI x y lo' hi'
  rw [run] at made
  have made : z = ⟨x.bv+y.bv⟩ := by simpa using made
  exact ⟨z,run,made.symm,v⟩

abbrev Walk := core.iter.adapters.chain.Chain (core.iter.sources.once.Once (Section)) (core.option.IntoIter (Section))

abbrev next (it : Walk) := core.iter.adapters.chain.Chain.next (core.iter.traits.iterator.IteratorOnce (Section)) (core.iter.traits.iterator.IteratorIntoIterOption (Section)) it

/-- One round: the check goes on after a section that fits, and it gives up at any other. -/
theorem round {words code : Section} {it it' : Walk} (step : next it = ok (some code,it')) :
    (Fits code words → plt.check_x86_64_reach_loop.body words it = ok (.cont it')) ∧ ∀ r, plt.check_x86_64_reach_loop.body words it = ok r → ¬Fits code words → ∃ e, r = .done (.Err e) := by
  have wide (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = (x.val : Int) := by simp
  have small (x : Std.U64) : x.val < 2^64 := x.hBounds
  have a := small code.addr; have b := small code.size; have c := small words.addr; have d := small words.size
  obtain ⟨p,p1,p2,pv⟩ := Straight.minusI128 (core.convert.num.FromI128U64.from words.addr) (core.convert.num.FromI128U64.from code.addr)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  rw [wide,wide] at pv
  obtain ⟨low,q1,q2,qv⟩ := Straight.minusI128 p (core.convert.num.FromI128U64.from code.size) (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide] at qv
  obtain ⟨r,r1,r2,rv⟩ := plus (core.convert.num.FromI128U64.from words.addr) (core.convert.num.FromI128U64.from words.size)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  rw [wide,wide] at rv
  obtain ⟨high,s1,s2,sv⟩ := Straight.minusI128 r (core.convert.num.FromI128U64.from code.addr) (by rw [wide]; omega) (by rw [wide]; omega)
  rw [wide] at sv
  have least : (core.convert.num.FromI128I32.from core.num.I32.MIN).val = -2^31 := by decide +kernel
  have most : (core.convert.num.FromI128I32.from core.num.I32.MAX).val = 2^31-1 := by decide +kernel
  have below : low < core.convert.num.FromI128I32.from core.num.I32.MIN ↔ ¬code.addr.val+code.size.val ≤ words.addr.val+2^31 := by rw [IScalar.lt_equiv,least]; omega
  have above : high > core.convert.num.FromI128I32.from core.num.I32.MAX ↔ ¬words.addr.val+words.size.val < code.addr.val+2^31 := by rw [gt_iff_lt,IScalar.lt_equiv,most]; omega
  unfold plt.check_x86_64_reach_loop.body
  constructor
  · intro fits
    refine then_ step ?_
    refine then_ (a := core.convert.num.FromI128U64.from words.addr) rfl ?_
    refine then_ (a := core.convert.num.FromI128U64.from code.addr) rfl ?_
    refine then_ (a := p) (by first | exact p1 | exact congrArg ok p2) ?_
    refine then_ (a := core.convert.num.FromI128U64.from code.size) rfl ?_
    refine then_ (a := low) (by first | exact q1 | exact congrArg ok q2) ?_
    refine then_ (a := core.convert.num.FromI128U64.from words.addr) rfl ?_
    refine then_ (a := core.convert.num.FromI128U64.from words.size) rfl ?_
    refine then_ (a := r) (by first | exact r1 | exact congrArg ok r2) ?_
    refine then_ (a := core.convert.num.FromI128U64.from code.addr) rfl ?_
    refine then_ (a := high) (by first | exact s1 | exact congrArg ok s2) ?_
    refine then_ (a := core.convert.num.FromI128I32.from core.num.I32.MIN) rfl ?_
    refine (ite_eq_right fun h => below.mp h fits.1).trans ?_
    refine then_ (a := core.convert.num.FromI128I32.from core.num.I32.MAX) rfl ?_
    exact ite_eq_right fun h => above.mp h fits.2
  · intro r' body no
    obtain ⟨x,took,body⟩ := bound body
    cases same (step.symm.trans took)
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body
    obtain rfl := same (Eq.trans (by first | exact p1.symm | exact (congrArg ok p2).symm) e)
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body
    obtain rfl := same (Eq.trans (by first | exact q1.symm | exact (congrArg ok q2).symm) e)
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body
    obtain rfl := same (Eq.trans (by first | exact r1.symm | exact (congrArg ok r2).symm) e)
    obtain ⟨_,e,body⟩ := bound body; cases same e
    obtain ⟨_,e,body⟩ := bound body
    obtain rfl := same (Eq.trans (by first | exact s1.symm | exact (congrArg ok s2).symm) e)
    obtain ⟨_,e,body⟩ := bound body; cases same e
    by_cases one : low < core.convert.num.FromI128I32.from core.num.I32.MIN
    · replace body := (ite_eq_left one).symm.trans body
      repeat (obtain ⟨_,_,body⟩ := bound body)
      exact ⟨_,(same body).symm⟩
    · replace body := (ite_eq_right one).symm.trans body
      obtain ⟨_,e,body⟩ := bound body; cases same e
      by_cases two : high > core.convert.num.FromI128I32.from core.num.I32.MAX
      · replace body := (ite_eq_left two).symm.trans body
        repeat (obtain ⟨_,_,body⟩ := bound body)
        exact ⟨_,(same body).symm⟩
      · exact absurd ⟨Decidable.not_not.mp (below.not.mp one),Decidable.not_not.mp (above.not.mp two)⟩ no

/-- The sections that Bald checks: the one with the entries, and the one with the rest of them in an image with IBT. -/
theorem sections (code : Section) (lazy : Option (Section)) : IteratorStream.Reads (T := Section) next ⟨some ⟨some code⟩,⟨lazy⟩⟩ ([code] ++ lazy.toList) := by
  refine IteratorStream.chain _ _ (IteratorStream.once code) ?_
  cases lazy with
  | none => exact .nil (j := ⟨none⟩) rfl
  | some l => exact .cons (j := ⟨none⟩) rfl (.nil (j := ⟨none⟩) rfl)

theorem walk {words : Section} {it : Walk} {xs : List (Section)} (reads : IteratorStream.Reads next it xs) :
    ((∀ x ∈ xs, Fits x words) → plt.check_x86_64_reach_loop it words = ok (.Ok ())) ∧ (plt.check_x86_64_reach_loop it words = ok (.Ok ()) → ∀ x ∈ xs, Fits x words) := by
  induction reads with
  | @nil i j stop =>
    refine ⟨fun _ => ?_,fun _ => nofun⟩
    exact LoopRounds.last (by unfold plt.check_x86_64_reach_loop.body; exact then_ stop rfl)
  | @cons i j x xs step _ ih =>
    obtain ⟨on,off⟩ := round (words := words) step
    constructor
    · intro fits
      exact (LoopRounds.more (on (fits x List.mem_cons_self))).trans (ih.1 fun y m => fits y (List.mem_cons_of_mem _ m))
    · intro run
      have here : Fits x words := by
        by_contra no
        unfold plt.check_x86_64_reach_loop at run
        rw [loop.eq_1] at run
        obtain ⟨r,body,run⟩ := ParseRun.bind_ok.mp run
        obtain ⟨e,rfl⟩ := off r body no
        cases same run
      have rest := ih.2 ((LoopRounds.more (on here)).symm.trans run)
      exact fun y m => (List.mem_cons.mp m).elim (fun h => h ▸ here) (rest y)

theorem starts (code words : Section) (lazy : Option Section) : plt.check_x86_64_reach code lazy words = plt.check_x86_64_reach_loop ⟨some ⟨some code⟩,⟨lazy⟩⟩ words := by
  unfold plt.check_x86_64_reach
  refine then_ (a := ⟨some code⟩) rfl ?_
  refine then_ (a := ⟨some ⟨some code⟩,⟨lazy⟩⟩) ?_ rfl
  unfold core.iter.traits.iterator.Iterator.chain.default
  exact then_ (a := ⟨lazy⟩) rfl rfl

/-- **If Bald goes on, all code of the PLT reaches all words.** -/
theorem check_fits {code words : Section} {lazy : Option (Section)} (run : plt.check_x86_64_reach code lazy words = ok (.Ok ())) :
    Fits code words ∧ ∀ l, lazy = some l → Fits l words := by
  have all := (walk (words := words) (sections code lazy)).2 ((starts code words lazy).symm.trans run)
  exact ⟨all code (by simp),fun l is => all l (by simp [is])⟩

/-- **It refuses no other link.** -/
theorem check_passes {code words : Section} {lazy : Option (Section)} (first : Fits code words) (second : ∀ l, lazy = some l → Fits l words) :
    plt.check_x86_64_reach code lazy words = ok (.Ok ()) :=
  (starts code words lazy).trans <| (walk (sections code lazy)).1 fun x m => by
    rcases List.mem_append.mp m with m | m
    · obtain rfl := List.mem_singleton.mp m; exact first
    · exact second x (by simpa using m)

/-- **So the assumption of the PLT's proof holds** (`Reaches`), if the sections have room for `n` entries and are where Bald writes them. -/
theorem reaches {code words : Section} {P : bald_x86_retpoline.plt.Plt} {s : bald_x86_retpoline.plt.Section} {n size : Nat} (fits : Fits code words)
    (at_ : s.address.val = code.addr.val) (got : P.got.address.val = words.addr.val) (room : size ≤ code.size.val) (table : 24+n*8 ≤ words.size.val) : PltWriter.Reaches P n s size := by
  unfold PltWriter.Reaches
  unfold Fits at fits
  omega

#print axioms check_fits
#print axioms check_passes
#print axioms reaches
end PltReach
