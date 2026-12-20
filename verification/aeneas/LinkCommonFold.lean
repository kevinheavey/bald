import LinkBindingCommon
import LinkReferenceRefines

/-! Feed raw surviving definitions of one name to the two translated
selectors. The returned Global and cache become the next call's inputs.
The reference collects tentative declarations separately. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding bald_resolve_binding.bald_resolve_types
open LinkResolve LinkBinding.Common
namespace LinkReference.Stream
open Extracted Selector
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Acc := State × Sections

def push (p : Inputs) (i : Std.Usize) (state : Acc) (d : Defn) : Result Acc := do
  if d.common.isSome then
    let (next,s) ← LinkBinding.Common.run state.1.2 (word d.size) d.value
      (⟨BitVec.ofNat _ d.kind⟩) state.2 i (fun _ => ok ())
    ok ((state.1.1,next),s)
  else
    let next ← step p state.1 d
    ok (next,state.2)

def scan (p : Inputs) (i : Std.Usize) (s : Sections) (ds : List Defn) : Result Acc :=
  ds.foldlM (push p i) ((false,start p.initial),s)

def flags (p : Inputs) (took : Bool) : Inputs :=
  if took then
    { p with initial := {p.initial with undef_type := (p.initial.undef_type &&& 240#u8) ||| 1#u8} }
  else p

def tentative (g : Global) (x : Summary) : Global :=
  { g with «def» := .Common (word x.size) (word x.alignment), rank := 2#u8, unique := 0#u8 }

def result (p : Inputs) (x : Summary) : State :=
  if x.pending then (x.ordinary.collision,tentative p.initial x)
  else image p x.ordinary

def snapshot (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary) (took : Bool) : Acc :=
  (result (flags p took) x, if took then s.set i 0#u32 else s)

variable {d : Defn} {x : Summary}

private theorem ordinary_pending (plain : d.common = none) :
    (x.add d).pending = (x.pending && d.weak) := by
  cases old : x.ordinary.winner with
  | none => simp [Summary.add,Summary.pending,LinkResolve.bind,plain,old]
  | some y =>
    cases w : y.weak <;> cases v : d.weak <;>
      simp [Summary.add,Summary.pending,LinkResolve.bind,plain,old,w,v]

private theorem ordinary_step (p : Inputs) (plain : d.common = none) (x : Summary) :
    step p (result p x) d = ok (result p (x.add d)) := by
  rw [result,result,ordinary_pending plain]
  cases active : x.pending with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,step_refines,Summary.add,plain,
      Option.isSome_none]
  | true =>
    have previous := (Bool.and_eq_true _ _).mp active |>.2
    simp only [ite_true,Bool.true_and,step]
    rw [LinkBinding.Common.ordinary _ _ _ _ _ _ _ rfl rfl]
    cases old : x.ordinary.winner with
    | none =>
      cases weak : d.weak <;>
        simp [image,Summary.add,LinkResolve.bind,plain,weak,old,tentative]
    | some y =>
      simp only [old,Option.all_some] at previous
      cases weak : d.weak <;>
        simp [image,Summary.add,LinkResolve.bind,plain,weak,previous,old,tentative]

theorem plain_step (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary)
    (took : Bool) (plain : d.common = none) :
    push p i (snapshot p i s x took) d = ok (snapshot p i s (x.add d) took) := by
  have eq : step p = step (flags p took) := by cases took <;> rfl
  simp [push,snapshot,plain,eq,ordinary_step _ plain]

private theorem accumulated (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary)
    (took : Bool) (yes : x.pending) (common : d.common.isSome)
    (old : x.size < 2^64 ∧ x.alignment < 2^64) (valid : d.size < 2^64 ∧ d.value ∣ 4096) :
    push p i (snapshot p i s x took) d = ok (snapshot p i s (x.add d) took) := by
  have next : (x.add d).pending := by
    simp only [Summary.add,common,ite_true,Summary.pending,Bool.true_and]
    exact ((Bool.and_eq_true _ _).mp yes).2
  have le := Nat.le_of_dvd (by decide : 0 < 4096) valid.2
  simp only [push,snapshot,result,yes,next,ite_true,common]
  rw [merge _ _ _ _ _ rfl rfl valid.2, greater old.1 valid.1, greater old.2 (by omega)]
  simp [Summary.add,common,tentative]

private theorem blocked (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary)
    (took : Bool) (yes : x.ordinary.winner.all Defn.weak = false) (common : d.common.isSome) :
    push p i (snapshot p i s x took) d = ok (snapshot p i s (x.add d) took) := by
  have next : (x.add d).pending = false := by simp [Summary.add,common,Summary.pending,yes]
  have prev : x.pending = false := by simp [Summary.pending,yes]
  obtain ⟨w,old,hard⟩ : ∃ w, x.ordinary.winner = some w ∧ w.weak = false := by
    cases h : x.ordinary.winner <;> simp_all
  simp only [push,snapshot,result,prev,next,Bool.false_eq_true,ite_false,common,ite_true]
  have rank : (image (flags p took) x.ordinary).2.rank = 3#u8 := by simp [image,old,hard]
  rw [LinkBinding.Common.strong _ _ _ _ _ rank]
  simp [Summary.add,common]

private theorem takeover (p : Inputs) (i : Std.Usize) (s : Sections) (x : Summary)
    (free : x.free) (empty : x.size = 0 ∧ x.alignment = 0)
    (common : d.common.isSome) (valid : d.value ∣ 4096) (kind : d.kind = 1) :
    push p i (snapshot p i s x false) d = ok (snapshot p i s (x.add d) true) := by
  obtain ⟨no,weak⟩ := (Bool.and_eq_true _ _).mp free
  have seen : x.seen = false := by simpa using no
  have prev : x.pending = false := by simp [Summary.pending,seen]
  have next : (x.add d).pending := by simp [Summary.add,common,Summary.pending,weak]
  simp only [push,snapshot,result,prev,next,Bool.false_eq_true,ite_false,common,ite_true,kind]
  cases old : x.ordinary.winner with
  | none =>
    have rank : (image (flags p false) x.ordinary).2.rank = 0#u8 := by simp [image,old,start]
    obtain ⟨ref,read⟩ := strongRef (image (flags p false) x.ordinary).2
    rw [undef _ _ _ _ _ rank read valid]
    match ref with
    | none | some .Forced | some .Expression | some (.File _) =>
      simp [image,old,start,install,tentative,flags,Summary.add,common,empty.1,empty.2]; rfl
  | some y =>
    simp only [old,Option.all_some] at weak
    let g := (image (flags p false) x.ordinary).2
    have facts : g.rank = 1#u8 ∧ g.unique = 0#u8 ∧ g.def = .Section (p.symbol y) := by
      simp [g,image,old,weak,flags]
    rw [LinkBinding.Common.weak _ _ _ _ _ facts.1 facts.2.1 facts.2.2 valid]
    simp [g,image,old,install,tentative,flags,Summary.add,common,empty.1,empty.2]
    rfl

theorem transition (p : Inputs) (i : Std.Usize) (s : Sections) {ds : List Defn} {k : Nat}
    (fit : ∀ x ∈ rows ds k, Fits x) (valid : Fits d) :
    let x := summary ds k
    let took := installed ds k
    push p i (snapshot p i s x took) d =
      ok (snapshot p i s (x.add d) (if x.free ∧ d.common.isSome then true else took)) := by
  intro x took
  by_cases raw : d.common = none
  · rw [plain_step _ _ _ _ _ raw]
    simp [raw]
  have common := Option.isSome_iff_ne_none.mpr raw
  obtain ⟨size,align,kind⟩ := valid raw
  by_cases free : x.free
  · obtain ⟨no,empty⟩ := uninstalled free
    unfold took
    rw [no,ite_eq_left ⟨free,common⟩]
    exact takeover _ _ _ _ free empty common align kind
  rw [ite_eq_right (fun h => free h.1)]
  cases prior : x.ordinary.winner.all Defn.weak with
  | false => exact blocked _ _ _ _ _ prior common
  | true =>
    have yes : x.pending := by
      cases h : x.seen <;> simp [Summary.free,Summary.pending,h,prior] at free ⊢
    exact accumulated _ _ _ _ _ yes common (fits fit) ⟨size,align⟩

theorem scan_rows (p : Inputs) (i : Std.Usize) (s : Sections) (ds : List Defn) (k : Nat)
    (fit : ∀ x ∈ rows ds k, Fits x) :
    scan p i s (rows ds k) = ok (snapshot p i s (summary ds k) (installed ds k)) := by
  induction ds using List.reverseRecOn with
  | nil => simp [scan,rows,snapshot,result,summary,requests,ordinaryDefs,Summary.pending,installed,
      spec,LinkResolve.strong,image,flags]; rfl
  | append_singleton ds d ih =>
    have h : rows (ds ++ [d]) k = rows ds k ++ rows [d] k := by simp [rows]
    rw [h] at fit
    obtain ⟨before,after⟩ := List.forall_mem_append.mp fit
    have prev := ih before
    rw [Selector.append,append_installed,h]
    by_cases key : d.key = k
    · have one : rows [d] k = [d] := by simp [rows,key]
      rw [one] at after ⊢
      unfold scan at prev ⊢
      rw [List.foldlM_append,prev]
      simp only [List.foldlM_cons,Bind.bind,key,ite_true,true_and,transition p i s before (after d (by simp)),bind_ok,
        List.foldlM_nil]
      rfl
    have skip : rows [d] k = [] := by simp [rows,key]
    simpa [skip,key] using prev

open LinkObjects in
theorem scan_input {r : Request} {j : Job} (ok : prepare r = .ok j) (p : Inputs)
    (i : Std.Usize) (s : Sections) (k : Nat) :
    let ds := unmasked j.source.input
    let x := summary ds k
    scan p i s (rows ds k) = Result.ok (snapshot p i s x (installed ds k)) ∧
    x.effective k = spec (candidates j.source.input k) := by
  obtain ⟨_,_,parsed⟩ := prepared_inputs ok
  exact ⟨scan_rows _ _ _ _ _ (inputs ok),effective _ (parsed_plan parsed).sound k⟩

end LinkReference.Stream
