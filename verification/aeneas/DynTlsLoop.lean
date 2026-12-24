import DynTlsFilter
import Straight

open Aeneas Aeneas.Std Result ControlFlow bald_layout_segments
open core.iter.traits.iterator core.iter.adapters IteratorStream
open bald_layout_merge_types

namespace Relr.Dynamic.TlsLayout.Extracted

abbrev Scan := chain.Chain (core.iter.sources.once.Once OutputSection)
  (filter_map.FilterMap (enumerate.Enumerate (core.slice.iter.Iter OutputSection)) tls_layout_in.closure)
abbrev next := chain.Chain.next (IteratorOnce OutputSection) selected
abbrev Fields := Std.U64 × Std.U64 × Std.U64 × Std.U64 × Std.U64 × Std.U64

def acc : Fields → Mir.Acc
  | (v,p,o,a,f,m) => ⟨v.val, p.val, o.val, a.val, f.val, m.val⟩

def run (it : Scan) : Fields → Result Fields
  | (v,p,o,a,f,m) => tls_layout_in_loop it v p o a f m

theorem result {T : Type} {m : Result T} {p : T → Prop}
    (ok : WP.spec m p) : ∃ z, m = Result.ok z ∧ p z := by
  cases h : m <;> simp_all

theorem maximum (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU64.max
  split <;> scalar_tac

def update (s : OutputSection) (last : Std.U64) : Fields → Fields
  | (v,p,o,a,f,m) =>
    (if s.addr < v then s.addr else v, if s.addr < v then s.lma else p, if s.addr < v then s.offset else o,
      core.cmp.impls.OrdU64.max a s.align,
      if (view s).nobits then f else core.cmp.impls.OrdU64.max f last,
      core.cmp.impls.OrdU64.max m last)

theorem updateAcc (s : OutputSection) (last : Std.U64) (endEq : last.val = s.addr.val + s.size.val) (a : Fields) :
    acc (update s last a) = Mir.advance (acc a) (view s) := by
  obtain ⟨v,p,o,a,f,m⟩ := a
  simp only [update, acc, Mir.advance, maximum, endEq]
  simp only [view, show (s.addr < v) = (s.addr.val < v.val) by rfl]
  by_cases hv : s.addr.val < v.val <;> by_cases hn : s.sh_type = 8#u32 <;>
    simp [hv, hn, endEq]

def fits (s : OutputSection) := s.addr.val + s.size.val ≤ Std.U64.max

-- A build without overflow checks wraps instead.
set_option linter.unusedSimpArgs false in
theorem walk {it xs} (read : Reads next it xs) (bound : ∀ s ∈ xs, fits s) (a : Fields) :
    ∃ z, run it a = ok z ∧ acc z = (xs.map view).foldl Mir.advance (acc a) := by
  induction read generalizing a with
  | @nil i j stop =>
    refine ⟨a, ?_, rfl⟩
    obtain ⟨v,p,o,a,f,m⟩ := a
    unfold next at stop
    simp only [run, tls_layout_in_loop]
    rw [loop.eq_def]
    simp [tls_layout_in_loop.body, stop]
  | @cons i j s xs h _ ih =>
    obtain ⟨last,add,wrap,endEq⟩ := Straight.plus64 s.addr s.size (bound s (by simp))
    obtain ⟨z,hz,hacc⟩ := ih (fun x hx => bound x (by simp [hx])) (update s last a)
    refine ⟨z, ?_, ?_⟩
    · obtain ⟨v,p,o,a,f,m⟩ := a
      unfold next at h
      have one : tls_layout_in_loop.body i v p o a f m =
          ok (cont (j,update s last (v,p,o,a,f,m))) := by
        simp [tls_layout_in_loop.body, h, lift, add, wrap, nobits,
          bald_address_domains.Lma.get, bald_address_domains.FileOffset.get, update]
        cases hn : (view s).nobits <;> by_cases hv : s.addr.val < v.val <;> simp [hv]
      simp only [run, tls_layout_in_loop]
      rw [loop.eq_def]
      simp only [one, bind_ok]
      exact hz
    · rw [hacc, updateAcc s last endEq]
      rfl

end Relr.Dynamic.TlsLayout.Extracted
