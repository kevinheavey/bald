import MachoChained
import MachoChainLinks
import MachoOctets

/-! The words that Bald gives the fixups of an image, as the reference's.
The translation of bald-macho-chained has types of its own for those of
bald-macho-chain-encoding, so the first lemmas move between them. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables.Chain (Slot encode inline)
open MachoChainWords (Agrees)
open MachoOctets (step)
namespace bald_macho_chained.MachoChainedWords

local notation "Auth" => bald_macho_chain_encoding.Auth
local notation "Kind" => bald_macho_chain_encoding.PreparedFixupKind

def auth (a : Auth) : _root_.bald_macho_chain_encoding.Auth := ⟨a.key,a.diversity,a.addr_div⟩

def kind : Kind → _root_.bald_macho_chain_encoding.PreparedFixupKind
  | .Rebase t => .Rebase t
  | .Bind r d => .Bind r d

/-- Take a step that both runs begin with. -/
macro "along" run:ident : tactic => `(tactic| (
  obtain ⟨_,h,$run⟩ := step $run
  refine (Straight.pass h _).trans ?_
  clear h))

theorem worth {α E F} {x w : α} (run : (ok (.Ok x) : Result (core.result.Result α E)) = ok (.Ok w)) :
    (ok (.Ok x) : Result (core.result.Result α F)) = ok (.Ok w) := by
  have : x = w := by simpa using run
  rw [this]

/-- Two runs that go on alike and only differ in the type of their errors. -/
macro "alike" run:ident : tactic => `(tactic| (
  try simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at $run:ident ⊢
  repeat along $run
  exact worth $run))

private theorem fits {bits : Std.U32} {t : Std.U64} (run : bald_macho_chain_encoding.rebase_target_fits bits t = ok (.Ok ())) :
    _root_.bald_macho_chain_encoding.rebase_target_fits bits t = ok (.Ok ()) := by
  unfold bald_macho_chain_encoding.rebase_target_fits at run
  unfold _root_.bald_macho_chain_encoding.rebase_target_fits
  iterate 4 along run
  split at run
  · simp at run
  · rename_i h; exact ite_eq_right h

private theorem plain (k : Kind) (n w : Std.U64) (run : bald_macho_chain_encoding.pack k n = ok (.Ok w)) :
    _root_.bald_macho_chain_encoding.pack (kind k) n = ok (.Ok w) := by
  cases k with
  | Bind r d => unfold bald_macho_chain_encoding.pack at run; unfold _root_.bald_macho_chain_encoding.pack; alike run
  | Rebase t =>
    unfold bald_macho_chain_encoding.pack at run
    unfold _root_.bald_macho_chain_encoding.pack
    iterate 2 along run
    obtain ⟨r,h,run⟩ := step run
    cases r with
    | Err e => exact absurd run (by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from])
    | Ok u =>
      refine (Straight.pass (fits h) _).trans ?_
      alike run

private theorem arm64e (k : Kind) (au : Option Auth) (n w : Std.U64)
    (run : bald_macho_chain_encoding.pack_arm64e k au n = ok (.Ok w)) :
    _root_.bald_macho_chain_encoding.pack_arm64e (kind k) (au.map auth) n = ok (.Ok w) := by
  cases k with
  | Bind r d =>
    unfold bald_macho_chain_encoding.pack_arm64e at run; unfold _root_.bald_macho_chain_encoding.pack_arm64e
    dsimp only [kind]
    cases au <;> alike run
  | Rebase t =>
    unfold bald_macho_chain_encoding.pack_arm64e at run
    unfold _root_.bald_macho_chain_encoding.pack_arm64e
    iterate 5 along run
    cases au with
    | none =>
      iterate 2 along run
      obtain ⟨r,h,run⟩ := step run
      cases r with
      | Err e => exact absurd run (by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from])
      | Ok u =>
      refine (Straight.pass (fits h) _).trans ?_
      alike run
    | some a =>
      along run
      split at run
      · simp at run
      · rename_i h; refine (ite_eq_right h).trans ?_; alike run

private theorem inlined (arm : Bool) (au : Option Auth) (d : Std.I64) :
    bald_macho_chain_encoding.inline_bind_addend_fits arm au d =
      _root_.bald_macho_chain_encoding.inline_bind_addend_fits arm (au.map auth) d := by
  cases au <;> rfl

private theorem strided (arm : Bool) (n : Std.U64) :
    bald_macho_chain_encoding.Stride.checked arm n = _root_.bald_macho_chain_encoding.Stride.checked arm n := rfl

/-- A pointer's contents without the link. `base` is added to a target that
is an offset where the format holds addresses. -/
def slot (absolute arm : Bool) (base : Std.U64) (f : bald_macho_chain_encoding.Fixup)
    (record : Option bald_macho_chain_encoding.ImportRecordId) : Slot :=
  match f.kind with
  | .Rebase t =>
    let t := if absolute ∧ (arm = false ∨ f.auth = none) then (t.val + base.val) % 2 ^ 64 else t.val
    ⟨false,t % 2 ^ 56,t / 2 ^ 56,0,f.auth.map fun a => MachoChainWords.auth (auth a)⟩
  | .Bind _ d =>
    let a := f.auth.map fun a => MachoChainWords.auth (auth a)
    ⟨true,(record.map UScalar.val).getD 0,0,if inline arm a d.val then d.val else 0,a⟩

private theorem packed {k : Kind} {au : Option Auth} {n w : Std.U64} {arm : Bool} (alone : arm = false → au = none)
    (ready : MachoChainWords.Prepared arm (au.map auth) (kind k)) (run : pages.packed k au n arm = ok (.Ok w)) :
    encode arm (MachoChainWords.slot (kind k) (au.map auth)) n.val = .ok w.val := by
  unfold pages.packed at run
  have agreed {a : Result (core.result.Result Std.U64 _root_.bald_macho_chain_encoding.Unfit)} {b} (h : Agrees a b)
      (r : a = ok (.Ok w)) : b = .ok w.val := by
    obtain ⟨q,e,is⟩ := h
    rw [r] at e
    obtain rfl := by simpa using e
    exact is
  cases arm
  · obtain rfl := alone rfl
    simp only [Bool.false_eq_true,ite_false,strided,MachoChainWords.stride] at run
    by_cases small : n.val < 2 ^ 12
    · simp only [small,ite_true,bind_ok] at run
      obtain ⟨r,h,run⟩ := step run
      cases r with
      | Err e => simp at run
      | Ok v =>
        obtain rfl : v = w := by simpa using run
        exact agreed (MachoChainWords.plain _ n small ready) (plain k n v h)
    · simp only [small,ite_false,bind_ok] at run
      obtain ⟨r,h,run⟩ := step run
      simp at run
  · simp only [ite_true,strided,MachoChainWords.stride] at run
    by_cases small : n.val < 2 ^ 11
    · simp only [small,ite_true,bind_ok] at run
      obtain ⟨r,h,run⟩ := step run
      cases r with
      | Err e => simp at run
      | Ok v =>
        obtain rfl : v = w := by simpa using run
        exact agreed (MachoChainWords.arm64e _ _ n small ready) (arm64e k au n v h)
    · simp only [small,ite_false,bind_ok] at run
      obtain ⟨r,h,run⟩ := step run
      simp at run

/-- The word of a fixup is the reference's. Import records are numbered
from zero to at most 2^24, and only arm64e has authenticated pointers. -/
theorem word {absolute arm : Bool} {f : bald_macho_chain_encoding.Fixup}
    {record : Option bald_macho_chain_encoding.ImportRecordId} {n base w : Std.U64}
    (alone : arm = false → f.auth = none) (few : ∀ r ∈ record, r.val < 2 ^ 24)
    (run : pages.word absolute f record n arm base = ok (.Ok w)) :
    encode arm (slot absolute arm base f record) n.val = .ok w.val := by
  obtain ⟨at_,k,au⟩ := f
  replace alone : arm = false → au = none := alone
  unfold pages.word at run
  cases k with
  | Rebase t =>
    have size : Std.U64.size = 2 ^ 64 := by simp [Std.U64.size,Std.U64.numBits]
    have moved : (Std.U64.wrapping_add t base).val = (t.val + base.val) % 2 ^ 64 := by
      exact (UScalar.wrapping_add_val_eq t base).trans (by simp [size])
    have go : ∀ t' : Std.U64, pages.packed (.Rebase t') au n arm = ok (.Ok w) →
        t'.val = (if absolute ∧ (arm = false ∨ au = none) then (t.val + base.val) % 2 ^ 64 else t.val) →
        encode arm (slot absolute arm base ⟨at_,.Rebase t,au⟩ record) n.val = .ok w.val := by
      intro t' run is
      have := packed (k := .Rebase t') alone trivial run
      simpa only [MachoChainWords.slot,kind,slot,is,Option.map_map,Function.comp_def] using this
    cases absolute <;> cases arm <;> cases au <;> simp [core.option.Option.is_none] at run <;>
      exact go _ run (by simp [size])
  | Bind i d =>
    cases record with
    | none => simp at run
    | some r =>
      have keep := MachoChainWords.kept arm (au.map auth) d (fun h => by rw [alone h]; rfl)
      simp only [inlined,keep,bind_ok] at run
      obtain ⟨d',pick,run⟩ := step run
      have is : d'.val = if inline arm (au.map fun a => MachoChainWords.auth (auth a)) d.val then d.val else 0 := by
        rw [Option.map_map] at pick
        split at pick <;> rename_i h <;> obtain rfl := by simpa using pick
        · exact (ite_eq_left h).symm
        · exact (ite_eq_right h).symm
      have ready : MachoChainWords.Prepared arm (au.map auth) (kind (.Bind r d')) := by
        refine ⟨few r rfl,?_⟩
        rw [is,Option.map_map]
        change inline arm (au.map fun a => MachoChainWords.auth (auth a)) _ = true
        split
        · assumption
        · cases arm <;> cases au <;> rfl
      have := packed alone ready run
      simpa only [MachoChainWords.slot,kind,slot,is,Option.map_map,Function.comp_def,Option.map_some,Option.getD_some] using this

#print axioms word

end bald_macho_chained.MachoChainedWords
