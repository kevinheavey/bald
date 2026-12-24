import RunLoop

/-! An output section holds thread-local data only, or none, since `store` and `store_run` refuse an input of the other kind. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open StoreInput StoreLink
namespace ThreadSections

/-- SHF_TLS. -/
def tls (f : Std.U64) : BitVec 64 := f.bv &&& 1024#64

/-- What storing an input checks, if the section has one already. `seen` gives the flags that it looks at. -/
def Checks (put : OutputSection → Item → Std.U64 → OutputSection → Prop) (seen : Item → Std.U64) : Prop :=
  ∀ s x o s', put s x o s' → bald_output_section_bits.HostedInputs.any s.inputs = ok true → tls s.flags = tls (seen x)

theorem noted_any (i : bald_output_section_bits.HostedInputs) : bald_output_section_bits.HostedInputs.any (i ||| 1#u8) = ok true := by
  have : ∀ b : BitVec 8, (b ||| 1#8) &&& 3#8 ≠ 0#8 := by decide +kernel
  unfold bald_output_section_bits.HostedInputs.any
  simp only [global_simps,lift,bind_ok,ok.injEq,bne_iff_ne,ne_eq]
  intro h
  exact this i.bv ((UScalar.eq_equiv_bv_eq _ _).mp h)

/-- Each section has the kind of its inputs. -/
def Kinds (out : OutSecs) (past : List Place) : Prop := ∀ k s, out.secs.val[k]? = some s →
  bald_output_section_bits.HostedInputs.any s.inputs = ok true ∧ ∀ m ∈ past, m.2.1 = k → tls m.1.flags = tls s.flags

theorem took_tls {lld : Bool} {old new : OutputSection} {x : Item} {o : Std.U64} (t : Took lld old new x o) :
    tls new.flags = tls old.flags ||| tls x.flags := by
  have cut (y : BitVec 64) : y &&& 1024#64 = (y &&& ~~~48#64) &&& 1024#64 := by rw [BitVec.and_assoc]; congr 1
  have wide : (gain lld).bv &&& 1024#64 = 1024#64 := by cases lld <;> decide
  have h := congrArg (· &&& 1024#64) t.flags
  simp only [lasting] at h
  unfold tls
  rw [cut new.flags.bv,h,BitVec.and_comm _ (1024#64),BitVec.and_or_distrib_left,BitVec.and_comm (1024#64),BitVec.and_comm (1024#64),← cut,← cut]
  show old.flags.bv &&& 1024#64 ||| (x.flags.bv &&& (gain lld).bv) &&& 1024#64 = _
  rw [BitVec.and_assoc,wide]

theorem filled_kinds {r : Lookup} {put : OutputSection → Item → Std.U64 → OutputSection → Prop} (rule : Rule r) {seen : Item → Std.U64} (checks : Checks put seen)
    {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled r put out xs ps last)
    {past : List Place} (st : Stands r out past) (room : out.secs.val.length + xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x)
    (puts : ∀ x ∈ xs, ∀ s o s', put s x o s' → Took r.lld s s' x o) (one : ∀ x ∈ xs, tls x.flags = tls (seen x)) (kinds : Kinds out past) :
    Kinds last (past ++ places xs ps) := by
  induction f generalizing past with
  | nil => simpa [places] using kinds
  | @cons out mid last x xs i j o s s' ps run isJ at_ stored _ ih =>
    simp only [List.length_cons] at room
    have took := puts x (by simp) _ _ _ stored
    obtain ⟨next,size,_⟩ := next_stands rule st (by omega) (fit x (by simp)) run isJ at_ took
    obtain ⟨i',mid',t,run',found⟩ := rule.finds out past x st (by omega) (fit x (by simp))
    rw [run] at run'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using run')
    have jv : j.val = i.val := by
      have : (UScalar.cast .Usize i : Std.Usize) = j := by simpa [OutputSectionId.index] using isJ
      rw [← this]; simp
    have here := found.here
    rw [jv,here] at at_; cases at_
    have marked : bald_output_section_bits.HostedInputs.any s'.inputs = ok true := by rw [took.noted]; exact noted_any _
    have agree := checks _ _ _ _ stored
    have kind : tls s'.flags = tls x.flags := by
      rw [took_tls took]
      by_cases empty : past.filter (·.2.1 == i.val) = []
      · have h := congrArg (· &&& 1024#64) found.waits.flags
        rw [empty] at h
        simp only [List.map_nil,List.foldl_nil,BitVec.zero_or,BitVec.and_comm _ (1024#64),BitVec.and_or_distrib_left] at h
        have cut (y : BitVec 64) : 1024#64 &&& (y &&& spread.bv) = y &&& 1024#64 := by
          rw [BitVec.and_comm,BitVec.and_assoc]; congr 1
        rw [cut,cut] at h
        exact h
      · obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil _ empty
        obtain ⟨mp,home⟩ := List.mem_filter.mp mem
        have low := (List.getElem?_eq_some_iff.mp (st.homes m mp)).1
        rw [show m.2.1 = i.val by simpa using home] at low
        have low : i.val < out.secs.val.length := by simpa [Lookup.keys] using low
        obtain ⟨_,noted⟩ := found.same _ (List.getElem?_eq_getElem low)
        rw [agree (by rw [noted]; exact (kinds _ _ (List.getElem?_eq_getElem low)).1),one x (by simp),BitVec.or_self]
    have new : Kinds {mid with secs := mid.secs.set j s'} (past ++ [(x,i.val,o.val)]) := by
      intro k u hu
      rw [show ({mid with secs := mid.secs.set j s'} : OutSecs).secs.val = mid.secs.val.set i.val s' by simp [jv],List.getElem?_set] at hu
      split at hu
      · rename_i e; subst e
        rw [ite_eq_left (List.getElem?_eq_some_iff.mp here).1] at hu
        cases hu
        refine ⟨marked,fun m mem home => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · have low := (List.getElem?_eq_some_iff.mp (st.homes m mem)).1
          rw [home] at low
          have low : i.val < out.secs.val.length := by simpa [Lookup.keys] using low
          have before_ := kinds _ _ (List.getElem?_eq_getElem low)
          obtain ⟨flags,noted⟩ := found.same _ (List.getElem?_eq_getElem low)
          rw [before_.2 m mem home,← flags,agree (by rw [noted]; exact before_.1),kind,one x (by simp)]
        · rw [List.mem_singleton.mp mem]; exact kind.symm
      · rename_i ne
        have old := kinds k u (found.others k u (Ne.symm ne) hu)
        refine ⟨old.1,fun m mem home => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact old.2 m mem home
        · rw [List.mem_singleton.mp mem] at home; exact absurd home ne
    have := ih next (by omega) (fun y m => fit y (by simp [m])) (fun y m => puts y (by simp [m])) (fun y m => one y (by simp [m])) new
    simpa [places,List.append_assoc] using this

/-- **Inputs of one section are all thread-local, or none is.** -/
theorem alike {r : Lookup} {put : OutputSection → Item → Std.U64 → OutputSection → Prop} (rule : Rule r) {seen : Item → Std.U64} (checks : Checks put seen)
    {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled r put out xs ps last) (start : Start out)
    (room : xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x) (puts : ∀ x ∈ xs, ∀ s o s', put s x o s' → Took r.lld s s' x o)
    (one : ∀ x ∈ xs, tls x.flags = tls (seen x)) : ∀ a ∈ places xs ps, ∀ c ∈ places xs ps, c.2.1 = a.2.1 → tls c.1.flags = tls a.1.flags := by
  have st := filled_stands rule f (start_stands start) (by simpa [start.1] using room) fit puts
  have kinds := filled_kinds rule checks f (start_stands start) (by simpa [start.1] using room) fit puts one fun k s h => by simp [start.1] at h
  rw [List.nil_append] at st kinds
  intro a ma c mc same
  have low := (List.getElem?_eq_some_iff.mp (st.homes a ma)).1
  have low : a.2.1 < last.secs.val.length := by simpa [Lookup.keys] using low
  have k := (kinds _ _ (List.getElem?_eq_getElem low)).2
  rw [k c mc same,k a ma rfl]

/-- The serial loop. -/
theorem serial_checks {lld : Bool} : Checks (Serial lld) (·.flags) := fun _ _ _ _ run some_ => (UScalar.eq_equiv_bv_eq _ _).mp (store_kind run some_)

/-- The loop over runs. -/
theorem run_checks : Checks RunLoop.Put (·.look) := fun _ _ _ _ run some_ => (UScalar.eq_equiv_bv_eq _ _).mp (RunLoop.run_kind run some_)

#print axioms alike
#print axioms serial_checks
#print axioms run_checks
end ThreadSections
