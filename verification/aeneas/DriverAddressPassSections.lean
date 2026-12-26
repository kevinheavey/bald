import LayoutOrdinary

/-! Calls on either side of address assignment in `bald-layout-assign-sections::prepare`.
The order indexes the output vector, not the list of input sections. In particular
the TLS scans see even sections omitted from the order. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverAddressPass
open LoadStage LayoutOrdinary

/-- Conditions on the section headers before assignment. -/
structure Simple (xs : Slice Step.Section) : Prop where
  localFree : ∀ s ∈ xs.val, s.flags.val &&& 1024 = 0
  ordinary : ∀ s ∈ xs.val, s.sh_type.val ≠ 7
  page : ∀ s ∈ xs.val, s.align.val ≤ 4096

/-- `ordinary::options` constructs this Link after the route checks.
On x86-64 the default maximum page is 4096, the GOT reserves three words
and with headers and no script relro_enabled reduces to the command flag. -/
def link (base headers : Std.U64) (apart now relro : Bool) : bald_layout_default_addresses.Link :=
  { base, headers, page := 4096#u64, relro_page := 4096#u64, separate := .Loadable,
    relro, now, reserved := 24#u64, word := 8#u64, apart }

theorem configured {xs : Slice Step.Section} (h : Simple xs) (base headers : Std.U64) (apart now : Bool) :
    ∃ o, bald_layout_default_addresses.options (link base headers apart now false) (over DefaultCalls.given xs) = ok (some o) ∧
      OrdinaryOptions.Given (link base headers apart now false) o ∧ o.lazy = 0#u64 := by
  obtain ⟨r,run,yes,no⟩ := OrdinaryOptions.options_exact (link base headers apart now false) (over DefaultCalls.given xs)
  cases r with
  | none =>
    rcases no rfl with ⟨s,mem,wide⟩ | bad
    · simp only [over,Slice.from_val,List.mem_map] at mem
      obtain ⟨t,m,rfl⟩ := mem
      exact absurd wide.1 (Nat.not_lt.mpr (h.page t m))
    · exact absurd ⟨⟨12,rfl⟩,⟨12,rfl⟩⟩ bad
  | some o =>
    have given := (yes o rfl).1
    exact ⟨o,run,given,by rw [given.lazy,ite_eq_left (.inr rfl)]⟩

theorem noGroups {xs : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section}
    (h : Simple xs) (row : LoadBody.Ordered xs order ss) (anchors : Slice Std.I64)
    (starts : Slice (String × Std.U64)) (empty : starts.val = []) :
    ∃ v, bald_layout_note_groups.note_groups (over grouped_ xs) order (none,anchors) starts = ok v ∧ v.val = [] := by
  have inside (id) (m : id ∈ order.val) : NoteGroups.number id < (over grouped_ xs).val.length := by
    have mem := List.mem_map_of_mem (f := fun i => xs.val[LoadBody.number i]?) m
    rw [row.row] at mem
    obtain ⟨s,_,eq⟩ := List.mem_map.mp mem
    simp only [over,Slice.from_val,List.length_map]
    exact (List.getElem?_eq_some_iff.mp eq.symm).1
  obtain ⟨v,run,g⟩ := NoteGroups.grouped _ _ inside anchors starts empty
  refine ⟨v,run,List.eq_nil_iff_forall_not_mem.mpr fun a m => ?_⟩
  have r := (g.runs a m).1
  obtain ⟨x,⟨_,_,at_⟩,note,_⟩ := r.each _ (Nat.le_refl _) r.range
  have mem := List.mem_of_getElem? at_
  simp only [over,Slice.from_val,List.mem_map] at mem
  obtain ⟨s,ms,rfl⟩ := mem
  exact h.ordinary s ms (congrArg (UScalar.val (ty := .U32)) note.1)

open Relr.Dynamic.TlsLayout

theorem noReservation {xs : Slice Step.Section} (h : Simple xs) :
    bald_layout_segments.has_tls_sections_in (over grouped xs) false = ok false := by
  rw [Extracted.reservation]
  congr 1
  apply List.any_eq_false.mpr
  intro x m
  simp only [over,Slice.from_val,List.mem_map] at m
  obtain ⟨_,⟨s,ms,rfl⟩,rfl⟩ := m
  have flag : (Extracted.view (grouped s)).flags &&& 1024 = 0 := h.localFree s ms
  simp [Mir.reserves,flag]

open bald_layout_segments core.iter.traits.iterator in
theorem noBlock (xs : Slice TlsStage.Seg) (clear_ : ∀ s ∈ xs.val, s.flags.val &&& 1024 = 0)
    (page : Std.U64) (members : Slice Std.Usize) (empty : members.val = []) :
    tls_layout_in xs .X86_64 page (false,members) = ok (none,0#u64) := by
  have none_ (ys : List TlsStage.Seg) (clear_ : ∀ s ∈ ys, s.flags.val &&& 1024 = 0) (i : Nat) :
      Mir.selectedFrom Extracted.view false [] i ys = [] := by
    induction ys generalizing i with
    | nil => rfl
    | cons s ss ih =>
      have flag : (Extracted.view s).flags &&& 1024 = 0 := clear_ s (by simp)
      simp [Mir.selectedFrom,Mir.includeAt,Mir.chosen,flag,ih (fun y m => clear_ y (List.mem_cons_of_mem _ m))]
  have read := Extracted.readSections xs false members 0#usize xs.val rfl
  rw [show Extracted.indices members = [] by simp [Extracted.indices,empty],none_ _ clear_] at read
  cases read with
  | nil stop =>
    change core.iter.adapters.filter_map.FilterMap.next Extracted.indexed Extracted.chooseFn ⟨⟨⟨xs,0⟩,0#usize⟩,(false,members)⟩ = _ at stop
    simp [tls_layout_in,core.slice.Slice.iter,Iterator.enumerate.trait_default,
      Iterator.enumerate.default,Iterator.filter_map.default,stop]

/-- The final scan needs only preservation of flags, irrespective of padding or order. -/
theorem noThread {xs ys : Slice Step.Section} (h : Simple xs)
    (flags : ys.val.map (·.flags) = xs.val.map (·.flags))
    (page : Std.U64) (members : Slice Std.Usize) (empty : members.val = []) :
    bald_layout_segments.tls_layout_in (over grouped ys) .X86_64 page (false,members) = ok (none,0#u64) := by
  refine noBlock _ ?_ page members empty
  intro s m
  simp only [over,Slice.from_val,List.mem_map] at m
  obtain ⟨u,mu,rfl⟩ := m
  have mem := List.mem_map_of_mem (f := fun s : Step.Section => s.flags) mu
  rw [flags] at mem
  obtain ⟨t,mt,e⟩ := List.mem_map.mp mem
  change u.flags.val &&& 1024 = 0
  rw [← e]
  exact h.localFree t mt

#print axioms configured
#print axioms noGroups
#print axioms noReservation
#print axioms noBlock
#print axioms noThread
end DriverAddressPass

namespace DriverAddressPass
open LoadStage

/-- Transport across `DefaultOrder.arranged`. Rank changes are harmless.
The only alignment change is for TLS, excluded at the input. -/
theorem arranged {now : Bool} {raw xs : Slice Step.Section}
    (h : Simple raw) (len : xs.val.length = raw.val.length)
    (kept : ∀ (k : Nat) s, raw.val[k]? = some s → ∃ t, xs.val[k]? = some t ∧ DefaultOrder.Kept now s t) :
    Simple xs ∧ xs.val.map (·.flags) = raw.val.map (·.flags) := by
  have back (t) (m : t ∈ xs.val) : ∃ s ∈ raw.val, t = { s with rank := t.rank } := by
    obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
    have lt := (List.getElem?_eq_some_iff.mp e).1
    rw [len] at lt
    obtain ⟨u,f,r⟩ := kept k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (f.symm.trans e)
    have no : raw.val[k].flags &&& 1024#u64 = 0#u64 := by
      rw [UScalar.eq_equiv,UScalar.val_and]
      exact h.localFree _ (List.getElem_mem lt)
    have al := r.align.resolve_right (fun bad => bad no)
    exact ⟨_,List.getElem_mem lt,by rw [r.same,al]⟩
  refine ⟨⟨fun t m => ?_,fun t m => ?_,fun t m => ?_⟩,?_⟩
  · obtain ⟨s,ms,e⟩ := back t m
    rw [e]; exact h.localFree s ms
  · obtain ⟨s,ms,e⟩ := back t m
    rw [e]; exact h.ordinary s ms
  · obtain ⟨s,ms,e⟩ := back t m
    rw [e]; exact h.page s ms
  · apply List.ext_getElem?
    intro k
    by_cases lt : k < raw.val.length
    · obtain ⟨t,f,r⟩ := kept k _ (List.getElem?_eq_getElem lt)
      simp only [List.getElem?_map,f,List.getElem?_eq_getElem lt,Option.map_some]
      rw [r.same]
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt lt),List.getElem?_eq_none (show xs.val.length ≤ k by omega)]

/-- The only fact about final placement used by the second TLS scan.
`OrdinaryStage.placed` supplies Sited on the *original* vector. -/
theorem placedFlags {raw xs ys : Slice Step.Section} {a : BaldStage.Addresses}
    (first : xs.val.map (·.flags) = raw.val.map (·.flags))
    (sites : LayoutStage.Sited (raw.val.map staged) a)
    (outputs : a.outputs = ys.val.map staged) :
    ys.val.map (·.flags) = xs.val.map (·.flags) := by
  have same := sites.same
  rw [outputs] at same
  have len := same.1
  simp only [List.length_map] at len
  rw [first]
  apply List.ext_getElem
  · simp [len]
  intro i l r
  simp only [List.length_map] at l r
  rw [List.getElem_map,List.getElem_map]
  exact (same.2 i (staged raw.val[i]) (staged ys.val[i])
    (by simp [List.getElem?_eq_getElem r]) (by simp [List.getElem?_eq_getElem l])).1

#print axioms arranged
#print axioms placedFlags
end DriverAddressPass
