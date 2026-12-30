import ThreadSections

/-! Both binners get through every link whose sections stay below 2^64 bytes and which doesn't put thread-local data in a section with
other data. So the theorems about their results are about something. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_bin_hinted (HintedSections)
open StoreInput StoreLink ThreadSections RunLookup
namespace BinnerEnds
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false

/-- The most that an input adds to a section. -/
def most (x : Item) : Nat := x.align.val + x.room.val
def total (xs : List Item) : Nat := (xs.map most).sum

/-- An input fits behind what the section holds. -/
theorem append_ends (s : OutputSection) (x : Item) (room : s.size.val + most x < 2^64) : ∃ o t, (do
    let (r,output2) ← append s x.kind x.align x.room
    let r1 ← core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleSharedStaticStrMisfit r Misfit.Size.constructor
    ok (r1,output2)) = ok (.Ok o,t) := by
  obtain ⟨r,t,run,value⟩ := SectionAppend.append_exact s x.kind x.align x.room x.power
  have pos := x.power.pos
  have up := RunPacking.up_spec pos s.size.val
  unfold most at room
  rw [ite_eq_left ⟨by omega,by show RunPacking.up _ _ + _ < _; omega⟩] at value
  obtain ⟨o,rfl,-⟩ := value
  exact ⟨o,t,by simp [run,core.result.Result.map_err]⟩

private theorem not_apart {a b : Std.U64} (h : tls a = tls b) : ((a ^^^ b) &&& 1024#u64 != 0#u64) = false := by
  simp only [bne_eq_false_iff_eq]
  refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
  show (a.bv ^^^ b.bv) &&& 1024#64 = 0#64
  have h : a.bv &&& 1024#64 = b.bv &&& 1024#64 := h
  ext i low
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero] at this ⊢
  revert this
  generalize a.bv[i] = p
  generalize b.bv[i] = q
  generalize (1024#64)[i] = r
  revert p q r
  decide

/-- `store` takes an input that is as thread-local as the section. -/
theorem store_ends (lld : Bool) (s : OutputSection) (x : Item) (same : tls s.flags = tls x.flags) (room : s.size.val + most x < 2^64) :
    ∃ o t, Serial lld s x o t := by
  obtain ⟨_,_,_,t,_,_⟩ := flag_values
  obtain ⟨mid,first,flagged⟩ := add_exact lld s x.flags x.entsize
  obtain ⟨o,new,run⟩ := append_ends mid x (by rw [flagged.rest]; exact room)
  refine ⟨o,new,?_⟩
  unfold Serial store
  rw [show Item.stored x = ⟨x.flags,x.kind,x.entsize,x.align,x.room⟩ from rfl]
  simp only [t,lift,bind_ok,not_apart same,Bool.false_eq_true,↓reduceIte,first]
  exact run

/-- So does `store_run`. -/
theorem put_ends (s : OutputSection) (x : Item) (same : tls s.flags = tls x.look) (room : s.size.val + most x < 2^64) :
    ∃ o t, RunLoop.Put s x o t := by
  obtain ⟨_,_,_,t,m,_⟩ := flag_values
  obtain ⟨o,new,run⟩ := append_ends {s with flags := s.flags ||| (x.flags &&& ~~~16#u64), inputs := s.inputs ||| 1#u8} x room
  refine ⟨o,new,?_⟩
  unfold RunLoop.Put runs.store_run
  rw [show RunLoop.run x = ⟨x.look,x.flags,x.kind,x.align,x.room⟩ from rfl]
  simp only [t,m,lift,bind_ok,not_apart same,Bool.false_eq_true,↓reduceIte,bald_output_section_bits.HostedInputs.add_ordinary]
  simp only [global_simps]
  exact run

private theorem pack_total (n : Nat) (xs : List Item) : (RunPacking.pack n (xs.map Item.item)).2 ≤ n + total xs := by
  induction xs generalizing n with
  | nil => simp [RunPacking.pack,total]
  | cons x xs ih =>
    have up := RunPacking.up_spec x.power.pos n
    have := ih (RunPacking.up x.align.val n + x.room.val)
    simp only [List.map_cons,RunPacking.pack,Item.item,total,List.sum_cons,most] at this ⊢
    omega

private theorem total_part {xs ys : List Item} (h : xs.Sublist ys) : total xs ≤ total ys := (h.map most).sum_le_sum fun _ _ => Nat.zero_le _

variable {r : Lookup} {put : OutputSection → Item → Std.U64 → OutputSection → Prop}

/-- What the section of an input is like. -/
theorem found_ready {out mid : OutSecs} {past : List Place} {x : Item} {i : OutputSectionId} {s : OutputSection} (st : Stands r out past) (kinds : Kinds out past)
    (found : Found r out mid past x i s) (one : tls x.flags = tls x.look) (alike : ∀ m ∈ past, r.key m.1 = r.key x → tls m.1.flags = tls x.flags) :
    tls s.flags = tls x.flags ∧ s.size.val ≤ total (past.map (·.1)) := by
  have size := congrArg Prod.snd found.waits.packed
  simp only at size
  refine ⟨?_,?_⟩
  · cases old : out.secs.val[i.val]? with
    | none => exact (found.fresh old).trans one.symm
    | some t =>
      obtain ⟨flags,-⟩ := found.same t old
      obtain ⟨-,m,mem,home⟩ := st.holds _ t old
      rw [flags,← (kinds _ t old).2 m mem home]
      refine alike m mem ?_
      have a := st.homes m mem
      have b : (r.keys mid)[i.val]? = some (r.key x) := by unfold Lookup.keys; rw [List.getElem?_map,found.here,Option.map_some,found.home]
      rw [home] at a
      rw [found.order] at b
      unfold OutputLookup.insert' at b
      split at b
      · exact Option.some.inj (a.symm.trans b)
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1] at b
        exact Option.some.inj (a.symm.trans b)
  · rw [size,show (past.filter (·.2.1 == i.val)).map (·.1.item) = ((past.filter (·.2.1 == i.val)).map (·.1)).map Item.item by simp [Function.comp_def]]
    refine (pack_total 0 _).trans ?_
    rw [Nat.zero_add]
    exact total_part (List.filter_sublist.map _)

/-- **The loop ends.** `put` is `store` or `store_run`. -/
theorem filled_ends (rule : Rule r) {seen : Item → Std.U64} (checks : Checks put seen) {Good : Item → Prop} (puts : ∀ s x o s', Good x → put s x o s' → Took r.lld s s' x o)
    (ends : ∀ s x, tls s.flags = tls x.flags → tls x.flags = tls x.look → s.size.val + most x < 2^64 → ∃ o s', put s x o s') (sees : ∀ x, tls x.flags = tls x.look → tls x.flags = tls (seen x)) :
    ∀ (xs : List Item) {out : OutSecs} {past : List Place}, Stands r out past → Kinds out past → out.secs.val.length + xs.length < 2^32 → (∀ x ∈ xs, r.Fit x) → (∀ x ∈ xs, Good x) →
      (∀ x ∈ xs, tls x.flags = tls x.look) → (∀ x ∈ xs, ∀ m ∈ past, r.key m.1 = r.key x → tls m.1.flags = tls x.flags) →
      (xs.Pairwise fun x y => r.key x = r.key y → tls x.flags = tls y.flags) → total (past.map (·.1)) + total xs < 2^64 →
      ∃ ps last, Filled r put out xs ps last := by
  intro xs
  induction xs with
  | nil => exact fun _ _ _ _ _ _ _ _ _ => ⟨[],_,.nil _⟩
  | cons x xs ih =>
    intro out past st kinds room fit good one old new sum
    simp only [List.length_cons] at room
    simp only [total,List.map_cons,List.sum_cons] at sum
    obtain ⟨i,mid,s,run,found⟩ := rule.finds out past x st (by omega) (fit x (by simp))
    obtain ⟨same,size⟩ := found_ready st kinds found (one x (by simp)) (old x (by simp))
    simp only [total] at size
    obtain ⟨o,s',stored⟩ := ends s x same (one x (by simp)) (by omega)
    have took := puts s x o s' (good x (by simp)) stored
    have isJ : OutputSectionId.index i = ok (UScalar.cast .Usize i) := rfl
    have at_ : mid.secs.val[(UScalar.cast .Usize i : Std.Usize).val]? = some s := by simpa using found.here
    obtain ⟨next,more,-⟩ := next_stands rule st (by omega) (fit x (by simp)) run isJ at_ took
    have kinds' := filled_kinds rule checks (.cons run isJ at_ stored (.nil _)) st (by simp; omega) (by simpa using fit x (by simp)) (fun y m s o s' h => puts s y o s' (good y (by simpa using .inl (List.mem_singleton.mp m))) h)
      (by simpa using sees x (one x (by simp))) kinds
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp new
    obtain ⟨ps,last,filled⟩ := ih next (by simpa [places] using kinds') (by omega) (fun y m => fit y (by simp [m])) (fun y m => good y (by simp [m])) (fun y m => one y (by simp [m]))
      (fun y my m mm key => by
        rcases List.mem_append.mp mm with mm | mm
        · exact old y (by simp [my]) m mm key
        · rw [List.mem_singleton.mp mm] at key ⊢; exact apart y my key) rest (by simp [total] at sum ⊢; omega)
    exact ⟨_,_,.cons run isJ at_ stored filled⟩

/-- **The serial binner ends**, in either mode: every input gets an output section. -/
theorem serial_ends (rule : Rule r) {out : OutSecs} (start : Start out) {xs : List Item} (room : xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x)
    (one : ∀ x ∈ xs, tls x.flags = tls x.look) (alike : xs.Pairwise fun x y => r.key x = r.key y → tls x.flags = tls y.flags) (small : total xs < 2^64) :
    ∃ ps last, Filled r (Serial r.lld) out xs ps last :=
  filled_ends rule serial_checks (Good := fun _ => True) (fun s x o s' _ => serial_puts s x o s') (fun s x a _ => store_ends _ s x a) (fun _ _ => rfl) xs
    (start_stands start) (fun k s h => by simp [start.1] at h) (by simpa [start.1] using room) fit (fun _ _ => trivial) one (by simp) alike (by simpa [total] using small)

/-- So does the loop over the runs of the files. -/
theorem runs_end (rule : Rule r) {out : OutSecs} (start : Start out) {xs : List Item} (room : xs.length < 2^32) (fit : ∀ x ∈ xs, r.Fit x)
    (trim : ∀ x ∈ xs, RunLoop.Trim r.lld x)
    (one : ∀ x ∈ xs, tls x.flags = tls x.look) (alike : xs.Pairwise fun x y => r.key x = r.key y → tls x.flags = tls y.flags) (small : total xs < 2^64) :
    ∃ ps last, Filled r RunLoop.Put out xs ps last :=
  filled_ends rule run_checks (Good := RunLoop.Trim r.lld) (fun _ _ _ _ => RunLoop.run_took) (fun s x a b => put_ends s x (a.trans b)) (fun _ h => h) xs
    (start_stands start) (fun k s h => by simp [start.1] at h) (by simpa [start.1] using room) fit trim one (by simp) alike (by simpa [total] using small)

variable {σ : Type} [Foreign σ] {names : Slice Std.U8 → Prop}

/-- GNU mode's loop with the cache does what the loop without it does. `RunLoop.gnu_filled` is the other direction. -/
theorem gnu_caches (honest : Honest σ names) {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled StoreGnu.gnu RunLoop.Put out xs ps last) :
    ∀ {past : List Place} {recent : runs.Recent}, Stands StoreGnu.gnu out past → Remembers names recent out → out.secs.val.length + xs.length < 2^32 →
      (∀ x ∈ xs, StoreGnu.gnu.Fit x) → (∀ x ∈ xs, RunLoop.Trim false x) → (∀ x ∈ xs, names x.called) → RunLoop.GnuRuns recent out xs ps last := by
  induction f with
  | nil => exact fun _ _ _ _ _ _ => .nil _ _
  | @cons out mid last x xs i j o s s' ps run isJ at_ stored _ ih =>
    intro past recent st rem room fit trim mine
    simp only [List.length_cons] at room
    have fits := fit x (by simp)
    obtain ⟨_,recent',_,_,look,run_,found,keep⟩ := gnu_same honest st (by omega) x fits (mine x (by simp)) rem
    rw [run] at run_
    obtain ⟨rfl,rfl⟩ : _ ∧ _ := by simpa using run_
    obtain ⟨next,size,grows⟩ := next_stands StoreGnu.gnu_rule st (by omega) fits run isJ at_ (RunLoop.run_took (trim x (by simp)) stored)
    exact .cons look isJ at_ stored (ih next (keep.grows grows) (by omega) (fun y m => fit y (by simp [m])) (fun y m => trim y (by simp [m])) fun y m => mine y (by simp [m]))

/-- LLD mode's loop with both caches does too. -/
theorem lld_caches (honest : Honest σ names) {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled StoreLld.lld RunLoop.Put out xs ps last) :
    ∀ {past : List Place} {hinted : HintedSections} {recent : runs.Recent}, Stands StoreLld.lld out past → Hints hinted out → Remembers names recent out → out.secs.val.length + xs.length < 2^32 →
      (∀ x ∈ xs, StoreLld.lld.Fit x) → (∀ x ∈ xs, RunLoop.Trim true x) → (∀ x ∈ xs, names x.called) → RunLoop.LldRuns hinted recent out xs ps last := by
  induction f with
  | nil => exact fun _ _ _ _ _ _ _ => .nil _ _ _
  | @cons out mid last x xs i j o s s' ps run isJ at_ stored _ ih =>
    intro past hinted recent st hints rem room fit trim mine
    simp only [List.length_cons] at room
    have fits := fit x (by simp)
    obtain ⟨_,_,_,_,_,look,run_,found,keep,keep'⟩ := lld_same honest st (by omega) x fits (mine x (by simp)) hints rem
    rw [run] at run_
    obtain ⟨rfl,rfl⟩ : _ ∧ _ := by simpa using run_
    obtain ⟨next,size,grows⟩ := next_stands StoreLld.lld_rule st (by omega) fits run isJ at_ (RunLoop.run_took (trim x (by simp)) stored)
    exact .cons look isJ at_ stored (ih next (keep.grows grows) (keep'.grows grows) (by omega) (fun y m => fit y (by simp [m])) (fun y m => trim y (by simp [m])) fun y m => mine y (by simp [m]))

#print axioms serial_ends
#print axioms runs_end
#print axioms gnu_caches
#print axioms lld_caches
end BinnerEnds
