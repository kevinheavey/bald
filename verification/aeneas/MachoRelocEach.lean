import MachoRelocNear
import MachoRelocSection

/-! One relocation of a section, given what Bald's lookups answer about it. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.InPlace (Want)
namespace MachoRelocEach
open MachoRelocNames MachoRelocNear MachoRelocSection

variable {N E L T : Type} {arm : Bool} {find : Names N E} {asks : section.Link L N E} {link : L} {sites : section.Sites T N E}
  {place : section.Place} {Kept : T → Prop} {Noted : Prop} {data : Slice Std.U8} {x : PairedRelocation} {w : Want}

theorem Near.frame {T : Nat → Prop} {w : Want} {now next : Slice Std.U8} (h : Near T now next) (own : ∀ j, T j → w.touches j) :
    Frame w now next :=
  ⟨h.size,fun j no => by rw [bytes_get,bytes_get,h.others j fun t => no (own j t)]⟩

/-- Bald only goes on after a refused field if it has noted an error. -/
def Refuses (asks : section.Link L N E) (link : L) (Noted : Prop) (r : bald_macho_types.RelocationInfo) (at_ : Option Std.U64) : Prop :=
  ∀ now e, Unreached Noted (asks.refuse link now r at_ e) ∨ ∃ y, asks.refuse link now r at_ e = ok (y,now) ∧ (y = .Ok () → Noted)

/-- The field and the state afterwards, on either architecture. -/
def filled (arm : Bool) (find : Names N E) (sites : section.Sites T N E) (now : Slice Std.U8) (f : Fixup) (names : N) (index : Std.Usize)
    (v : T) : Result (core.result.Result Unit (Failure E) × Slice Std.U8 × T) :=
  if arm then arm64.apply find sites now f names index v else do
    let (y,next) ← x86_64.apply find now f names
    ok (y,next,v)

theorem filled_near (now : Slice Std.U8) (f : Fixup) (names : N) (index : Std.Usize) (v : T)
    (eight : f.kind.val = 11 → f.width.val = 8) (four : 4 ≤ f.width.val) :
    Every (fun x => Near (Own (!arm) f) now x.2.1) (filled arm find sites now f names index v) := by
  cases arm with
  | true => exact arm_near now f names index v eight four
  | false => exact Every.pair fun y next run => .ok (x64_near now f names four _ run)

theorem single_meets {a : Std.I64} {f : Fixup} {names : N} (alone : x.pairing = .Single)
    (added : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok a) (placed : section.Place.fixup place x.reloc a = ok f)
    (checks : ∃ r, asks.check link x.reloc = ok r) (site : ∀ v, Kept v → ∃ v', sites.site v x.reloc = ok (names,v') ∧ Kept v')
    (refuses : Refuses asks link Noted x.reloc (some f.place))
    (own : ∀ j, Own (!arm) f j → w.touches j) (eight : f.kind.val = 11 → f.width.val = 8) (four : 4 ≤ f.width.val)
    (goes : ∀ now v, Kept v → now.val.length = data.val.length →
      (∀ j, w.touches j → (bytes now.val).data[j]? = (bytes data.val).data[j]?) →
      ∃ y next v', filled arm find sites now f names x.index v = ok (y,next,v') ∧ Kept v' ∧
        ((∃ e, y = .Err e) ∨ Does now next y (w.out (bytes now.val)))) :
    Meets (one arm find asks link sites place) Kept Noted data x w := by
  intro now v kept size fresh
  have start : one arm find asks link sites place now v x = section.single arm find asks sites now link v x.index x.reloc a place := by
    unfold one; simp only [added,alone,bind_ok]
  rw [start]
  obtain ⟨r,checked⟩ := checks
  cases r with
  | Err e =>
    refine .inr ⟨.Err e,now,v,?_,kept,nofun⟩
    simp only [section.single,checked,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
  | Ok u =>
    obtain ⟨v₁,named,kept₁⟩ := site v kept
    obtain ⟨y,next,v₂,run,kept₂,does⟩ := goes now v₁ kept₁ size fresh
    have near := filled_near (arm := arm) (find := find) (sites := sites) now f names x.index v₁ eight four _ run
    have same : section.single arm find asks sites now link v x.index x.reloc a place = (match y with
        | .Ok _ => ok (.Ok (),next,v₂)
        | .Err e => do let (r,out) ← asks.refuse link next x.reloc (some f.place) e; ok (r,out,v₂)) := by
      unfold filled at run
      cases arm with
      | true =>
        simp only [ite_true] at run
        simp only [section.single,checked,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,named,uncurry,placed,ite_true,run]
        cases y <;> rfl
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        obtain ⟨⟨y',next'⟩,ran,rest⟩ := bound run
        obtain ⟨rfl,rfl,rfl⟩ : y' = y ∧ next' = next ∧ v₁ = v₂ := by simpa using rest
        simp only [section.single,checked,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,named,uncurry,placed,Bool.false_eq_true,ite_false,ran]
        cases y' <;> rfl
    rw [same]
    cases y with
    | Ok _ => exact .inr ⟨.Ok (),next,v₂,rfl,kept₂,fun _ => .inr (does.resolve_left nofun)⟩
    | Err e =>
      rcases refuses next e with ⟨no,failed⟩ | ⟨r,said,noted⟩
      · exact .inl ⟨no,by simp [failed]⟩
      exact .inr ⟨r,next,v₂,by simp only [said,bind_ok,uncurry],kept₂,fun h => .inl ⟨noted h,Near.frame near own⟩⟩

theorem pair_meets {a : Std.I64} {m : bald_macho_types.RelocationInfo} {p n : Std.Usize} {names : N} (paired : x.pairing = .Subtrahend (some m))
    (added : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok a)
    (at_ : lift (IScalar.hcast .Usize x.reloc.r_address) = ok p) (width : bald_macho_types.RelocationInfo.field_width x.reloc = ok n)
    (second : asks.second link m = ok names) (refuses : Refuses asks link Noted x.reloc none)
    (own : ∀ j, Span p.val n.val j → w.touches j)
    (goes : (∃ e, asks.ends link x.reloc m = ok (.Err e)) ∨ ∃ ends, asks.ends link x.reloc m = ok (.Ok ends) ∧
      ∀ now : Slice Std.U8, now.val.length = data.val.length → (∀ j, w.touches j → (bytes now.val).data[j]? = (bytes data.val).data[j]?) →
        ∃ y next, difference.store find asks now link x.reloc m ends a names = ok (y,next) ∧ Does now next y (w.out (bytes now.val))) :
    Meets (one arm find asks link sites place) Kept Noted data x w := by
  intro now v kept size fresh
  have start : one arm find asks link sites place now v x = (do
      let (r,next) ← section.pair find asks now link x.reloc (some m) a
      ok (r,next,v)) := by
    unfold one; simp only [added,paired,bind_ok]
  rw [start]
  rcases goes with ⟨e,ends⟩ | ⟨ends,given,goes⟩
  · refine .inr ⟨.Err e,now,v,?_,kept,nofun⟩
    simp only [section.pair,ends,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok,uncurry]
  · obtain ⟨y,next,run,does⟩ := goes now size fresh
    have near := difference_near (find := find) now at_ width ends a names _ run
    cases y with
    | Ok _ =>
      refine .inr ⟨.Ok (),next,v,?_,kept,fun _ => .inr does⟩
      simp only [section.pair,given,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,second,uncurry,run]
    | Err e =>
      rcases refuses next e with ⟨no,failed⟩ | ⟨r,said,noted⟩
      · refine .inl ⟨no,?_⟩
        simp only [section.pair,given,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,second,uncurry,run,failed,bind_fail]
      refine .inr ⟨r,next,v,?_,kept,fun h => .inl ⟨noted h,Near.frame near own⟩⟩
      simp only [section.pair,given,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,second,uncurry,run,said]

#print axioms single_meets
#print axioms pair_meets

end MachoRelocEach
