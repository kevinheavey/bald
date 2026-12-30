import MachoShadow

/-! `liba.dylib libx.a libb.dylib`: both dylibs have `_a` and the private part 0 with `_c`. `_b` is weak in the first one. So no member of `libx.a` is loaded for `_a` or `_c`, but one is for `_b`. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
namespace MachoShadowExample
open MachoShadow

abbrev State := String → Option Nat

def inst : shadow.Firsts State String where
  enter w n i := ok (Function.update w n (some (lower (w n) i.val)))

def copy : core.marker.Copy String := ⟨⟨fun x => ok x,fun x _ => ok x⟩⟩

def iter : core.iter.traits.iterator.Iterator (List String) String where
  next xs := ok (xs.head?,xs.tail)

theorem reads : ∀ l, IteratorStream.Reads iter.next l l
  | [] => .nil rfl
  | _ :: l => .cons rfl (reads l)

def test : core.ops.function.Fn (String → Bool) String Bool where
  FnMutInst := { FnOnceInst := { call_once := fun p n => ok (p n) }, call_mut := fun p n => ok (p n,p) }
  call p n := ok (p n)

/-- What the private part has. -/
def part : Nat → List String
  | 0 => ["_c"]
  | _ => []

def inputs : List (Input String) := [⟨1#usize,(· == "_b"),true,["_a","_b"],[0]⟩,⟨2#usize,fun _ => false,false,["_a","_b"],[0]⟩]

def library (install : String) (names : Array MachoLink.LibraryExport) (position : Nat) : MachoLink.Linked :=
  { library := { (default : MachoLink.Library) with installName := install }, loading := .regular, names, position }

/-- The archive is at 1. -/
def linked : MachoLink.Inputs := { linked := #[library "/usr/lib/liba.dylib" #[⟨"_a",false,false⟩,⟨"_b",true,false⟩,⟨"_c",false,false⟩] 0,
  library "/usr/lib/libb.dylib" #[⟨"_a",false,false⟩,⟨"_b",false,false⟩,⟨"_c",false,false⟩] 2] }

theorem exports_iff (n : String) (i : Nat) : Exports part inputs n i ↔ (i = 1 ∧ (n = "_a" ∨ n = "_c")) ∨ (i = 2 ∧ (n = "_a" ∨ n = "_b" ∨ n = "_c")) := by
  simp only [Exports,inputs,part,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append]
  constructor
  · rintro (⟨rfl,w,h⟩ | ⟨rfl,_,h⟩)
    · refine .inl ⟨rfl,?_⟩
      rcases h with rfl | rfl | rfl <;> simp_all
    · exact .inr ⟨rfl,h⟩
  · rintro (⟨rfl,rfl | rfl⟩ | ⟨rfl,h⟩)
    · exact .inl ⟨rfl,by decide,.inl rfl⟩
    · exact .inl ⟨rfl,by decide,.inr (.inr rfl)⟩
    · exact .inr ⟨rfl,trivial,h⟩

/-- Whether a name's member of `libx.a` stays out. -/
def stays (n : String) : Bool := n == "_a" || n == "_c"

theorem hidden : ∃ w, run copy inst iter test (fun l => l) (fun p => p) part inputs (fun _ => none,fun _ => core.num.Usize.MAX) = ok w ∧
    ∀ n ∈ ["_a","_b","_c","_d"], ∃ t : Option Std.Usize, t.map (·.val) = w n ∧ shadow.hides t (some 2#usize) = ok (stays n) := by
  obtain ⟨w,run_,least⟩ := firsts_are (first := fun w : State => w) (names := part) copy (inst := inst) (fun _ _ _ => ⟨_,rfl,rfl⟩) (iter := iter) reads (fn := test) (test := fun p => p) (fun _ _ => rfl)
    inputs (w := fun _ => none) (fun _ => rfl) (by simp [inputs]) (by simp [inputs]; scalar_tac)
  refine ⟨w,run_,fun n mem => ?_⟩
  obtain ⟨from_,_⟩ := least n
  obtain ⟨t,is⟩ : ∃ t : Option Std.Usize, t.map (·.val) = w n := by
    cases h : w n with
    | none => exact ⟨none,rfl⟩
    | some m =>
      have small : m ≤ 2 := by rcases (exports_iff n m).mp (from_ m h) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      exact ⟨some (Std.Usize.ofNat m (by scalar_tac)),by simp⟩
  have sorted : linked.exports.Pairwise fun a b => a.2.position ≤ b.2.position := by
    simp [linked,library,MachoLink.Inputs.exports]
  have which (e) : e ∈ linked.exports ∧ e.1 = n ∧ e.2.provider.weak = false ∧ e.2.position < 1 → n = "_a" ∨ n = "_c" := by
    rintro ⟨h,rfl,weak,low⟩
    simp only [linked,library,MachoLink.Inputs.exports] at h
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  refine ⟨t,is,?_⟩
  rw [hides_is (x := linked) (f := id) (s := n) (names := part) (xs := inputs) (by rw [is]; exact least n) sorted (r := { offered := linked.offered [] }) rfl (place := 1)
    (fun e h a b c => ⟨1,(exports_iff _ _).mpr (.inl ⟨rfl,which e ⟨h,a,b,c⟩⟩),by decide⟩) (fun i h lt => ?_)]
  · congr 1
    rw [Bool.eq_iff_iff,provided_by (x := linked) sorted rfl]
    constructor
    · rintro ⟨e,h⟩; rcases which e h with rfl | rfl <;> rfl
    · intro h
      simp only [stays,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with rfl | rfl <;> simp [linked,library,MachoLink.Inputs.exports]
  · rcases (exports_iff _ _).mp h with ⟨i1,h⟩ | ⟨i2,_⟩
    · rcases h with h | h <;> (obtain rfl : n = _ := h; simp [linked,library,MachoLink.Inputs.exports])
    · subst i2; exact absurd lt (by decide)

#print axioms hidden
end MachoShadowExample
