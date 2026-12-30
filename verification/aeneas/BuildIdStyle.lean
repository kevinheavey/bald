import BuildIdHex

/-! What the last `--build-id` option chooses. -/
open Aeneas Aeneas.Std Result
namespace bald_args_build_id
open bald_args_elf (BuildId)
open bald_args_elf_formats (BuildIdHash)
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str
variable {σ : Type} [Foreign σ]

/-- The hashes by name, with whether LLD knows the name too. -/
def styles : List (Str × BuildIdHash × Bool) := [
  (toStr "md5",.Md5,true),(toStr "xx",.Md5,false),(toStr "sha1",.Sha1,true),(toStr "tree",.Sha1,true),
  (toStr "fast",.Fast,true),(toStr "sha256",.Sha256,true)]

/-- A choice by its bytes. -/
inductive Choice where
  | off
  | ignored
  | hash (h : BuildIdHash)
  | hex (bytes : Bytes)
  | random
  | invalid (e : StyleError)

def view : Selection → Choice
  | .Disabled => .off
  | .IgnoredStyle => .ignored
  | .Selected (.Hash h) => .hash h
  | .Selected (.Hex bytes) => .hex bytes.val
  | .Selected (.Uuid _) | .Random => .random
  | .Invalid e => .invalid e

/-- `0x` and its digits, `none`, `uuid`, or a hash. LLD refuses any other style, and GNU ld goes without a build ID. -/
def chosen (style : Str) (lld : Bool) : Choice :=
  if [48#u8,120#u8] <+: style.val then
    match if lld then lldHex (style.val.drop 2) else (gnuHex (style.val.drop 2)).filter (· ≠ []) with
    | some bytes => .hex bytes
    | none => if lld then .invalid (.InvalidHex style) else .ignored
  else if style = toStr "none" then .off
  else if style = toStr "uuid" then .random
  else match styles.find? fun s => decide (style = s.1) && (!lld || s.2.2) with
    | some (_,h,_) => .hash h
    | none => if lld then .invalid (.Unknown style) else .ignored

private theorem strip (style : Str) : ∃ r, core.str.Str.strip_prefix core.str.pattern.PatternStr style (toStr "0x") = ok r ∧
    r.map Slice.val = if [48#u8,120#u8] <+: style.val then some (style.val.drop 2) else none := by
  have lit : Slice.val (toStr "0x") = [48#u8,120#u8] := by decide +kernel
  by_cases h : [48#u8,120#u8] <+: Slice.val style
  · have t : (Slice.val (toStr "0x")).isPrefixOf (Slice.val style) = true := List.isPrefixOf_iff_prefix.mpr (lit ▸ h)
    exact ⟨some (Str.dropBytes style 2),by simp [core.str.Str.strip_prefix,core.str.pattern.width,t,lit,h],by simp [h,Str.dropBytes]⟩
  · have t : (Slice.val (toStr "0x")).isPrefixOf (Slice.val style) = false := by
      rw [Bool.eq_false_iff]; exact fun c => h (lit ▸ List.isPrefixOf_iff_prefix.mp c)
    exact ⟨none,by simp [core.str.Str.strip_prefix,core.str.pattern.width,t],by simp [h]⟩

/-- Each request alone decides, whatever was chosen before. -/
theorem replaced (before : Selection) (request : Request) (lld : Bool) :
    ∃ after, before.apply request lld = ok after ∧ view after = match request with
      | .DefaultStyle => .hash .Sha1
      | .Disable => .off
      | .Style style => chosen style lld := by
  cases request with
  | DefaultStyle => exact ⟨_,rfl,rfl⟩
  | Disable => exact ⟨_,rfl,rfl⟩
  | Style style =>
    obtain ⟨r,cut,is⟩ := strip style
    cases r with
    | some digits =>
      have h : [48#u8,120#u8] <+: Slice.val style := by by_contra h; simp [h] at is
      have rest : digits.val = (Slice.val style).drop 2 := by simpa [h] using is
      have bytes : core.str.Str.as_bytes digits = ok digits := rfl
      have into : alloc.boxed.FromStr.from style = ok style := rfl
      cases lld with
      | true =>
        obtain ⟨r,run,is⟩ := lld_hex digits
        rw [rest] at is
        cases r <;> refine ⟨_,by simp [Selection.apply,parse_build_id,cut,bytes,into,run]; rfl,?_⟩ <;>
          simp only [Option.map_none,Option.map_some,ne_eq,decide_not] at is <;> simp [chosen,h,← is,view]
      | false =>
        obtain ⟨r,run,is⟩ := gnu_hex digits
        rw [rest] at is
        cases r <;> refine ⟨_,by simp [Selection.apply,parse_build_id,cut,bytes,into,run]; rfl,?_⟩ <;>
          simp only [Option.map_none,Option.map_some,ne_eq,decide_not] at is <;> simp [chosen,h,← is,view]
    | none =>
      have h : ¬ [48#u8,120#u8] <+: Slice.val style := by intro h; simp [h] at is
      have into : alloc.boxed.FromStr.from style = ok style := rfl
      have x1 : toStr "xx" ≠ toStr "sha1" := by decide +kernel
      have x2 : toStr "xx" ≠ toStr "tree" := by decide +kernel
      have x3 : toStr "xx" ≠ toStr "fast" := by decide +kernel
      have x4 : toStr "xx" ≠ toStr "sha256" := by decide +kernel
      simp only [Selection.apply,parse_build_id,cut,core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,core.convert.IntoFrom.into,into,decide_eq_true_eq,
        chosen,ite_eq_right h,styles,List.find?_cons,List.find?_nil]
      cases lld <;> split_ifs <;> refine ⟨_,by simp only [bind_ok,bind_tc_ok]; rfl,?_⟩ <;> simp_all [view]

/-- A random ID is what the system filled in, or its error. -/
theorem random_filled (r : core.result.Result Unit getrandom.error.Error) (bytes : Slice Std.U8)
    (filled : getrandom.fill (Array.to_slice (Array.repeat 16#usize 0#u8)) = ok (r,bytes)) :
    Selection.resolve (σ := σ) .Random = ok (match r with
      | .Ok _ => .Ok (some (.Uuid (Array.from_slice (Array.repeat 16#usize 0#u8) bytes)))
      | .Err e => .Err (.Entropy e)) := by
  have borrow : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.repeat 16#usize 0#u8) () = ok (Array.to_slice (Array.repeat 16#usize 0#u8),Array.from_slice (Array.repeat 16#usize 0#u8)) := by
    simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut]
  cases r <;>
  · simp only [Selection.resolve,borrow,filled,bind_ok,bind_tc_ok,uncurry]
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,StyleError.Entropy.constructor,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      P.Insts.CoreOpsFunctionFnOnceTupleErrorStyleError,P.Insts.CoreOpsFunctionFnOnceTupleErrorStyleError.call_once]

/-- Every other choice stands. -/
theorem resolved (s : Selection) (other : s ≠ .Random) : s.resolve = ok (match s with
    | .Disabled | .IgnoredStyle | .Random => .Ok none
    | .Selected id => .Ok (some id)
    | .Invalid e => .Err e) := by
  cases s <;> first | rfl | exact absurd rfl other

theorem resolved_example : Selection.resolve (σ := σ) (.Selected (.Hash .Sha1)) = ok (.Ok (some (.Hash .Sha1))) :=
  resolved _ (by simp)

#print axioms replaced
#print axioms random_filled
#print axioms resolved
#print axioms resolved_example
end bald_args_build_id
