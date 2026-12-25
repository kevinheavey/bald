import UnwindFound

/-! `Lists` implies the condition `unwinding` of the claim: if the linker knows where each record is, and the table finds it there, then the
reader of the claim finds it too. Nothing here depends on the kind of output or on the linker. -/
namespace SystemLink.Stages
open Std Relr Meaning

/-- The rows are in order, none is for the same address as another, and each leads to a record that starts with that address. That
goes for the linker's own records, too, which `Lists` doesn't mention. -/
def Listing.ordered (c : Case) (rows : Array Unwind.Row) : Bool :=
  (List.range (rows.size-1)).all (fun i => rows[i]!.1 < rows[i+1]!.1) && rows.all fun (code,at_) => c.subject at_ == some code

/-- The record at `a` leads back to a header, which has a zero in the place of such a distance. -/
def Listing.headed (c : Case) (a : Nat) : Bool := (c.number (a+4) 4).any fun back => back ≤ a+4 && c.number (a+4-back+4) 4 == some 0

/-- What `Case.unwinds` asks for besides `Lists`. The writer of the records owes this, too. -/
structure Listing.Tidy (c : Case) (l : Listing) : Prop where
  table : ∀ a rows, c.options.frameHeader = true → c.view.unwind c.bytes = some (a,rows) → Listing.ordered c rows = true
  registered : ∀ start rows, c.options.static = true → c.listing start = some rows → Listing.ordered c rows = true
  headers : ∀ a ∈ l, Listing.headed c a = true

/-- A search leads to the record at `a`, and that is the one of the inputs. -/
def Good (c : Case) (rows : Array Unwind.Row) (d : Described) : Prop := ∃ a code, Listing.written c d a = true ∧ Listing.headed c a = true ∧
  Listing.codeOf c d = some code ∧
  rows.size ≠ 0 ∧ Unwind.lookup rows code = (code,a) ∧ Compare.alone rows code d.size = true

theorem good_of_found {c : Case} {rows : Array Unwind.Row} {ds : List (Described × Nat)} (found : Listing.found c rows ds = true)
    (written : ∀ x ∈ ds, Listing.written c x.1 x.2 = true) (headed : ∀ x ∈ ds, Listing.headed c x.2 = true) : ∀ x ∈ ds, Good c rows x.1 := by
  intro ⟨d,a⟩ mem
  simp only [Listing.found,Bool.and_eq_true,List.all_eq_true] at found
  have := found.2 _ mem
  simp only [Option.any_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at this
  obtain ⟨code,is,⟨some_,hit⟩,alone⟩ := this
  exact ⟨a,code,written _ mem,headed _ mem,is,some_,hit,alone⟩

variable {p : Selection} {kept : Section → Bool} {i : Nat}

theorem describedIn_cons {hs : HashMap Nat Frames.Record} {r : Frames.Record} {start : Nat} (fde : r.cie = some start) {rest : List Frames.Record}
    {ds : List Described} (ok : describedIn p kept i hs (r :: rest) = .ok ds) :
    ∃ one others, describedIn p kept i hs [r] = .ok one ∧ describedIn p kept i hs rest = .ok others ∧ ds = one ++ others := by
  simp only [describedIn,fde] at ok ⊢
  cases h : describedIn p kept i hs rest with
  | error => simp [h,bind,Except.bind] at ok
  | ok others =>
    simp only [h,bind,Except.bind,pure,Except.pure] at ok ⊢
    split at ok
    next header _ =>
      cases sub : r.subject with
      | error => simp [sub] at ok
      | ok subject =>
        simp only [sub] at ok ⊢
        split at ok
        next f n off _ =>
          by_cases k : kept (f,n)
          · simp only [k,Bool.not_true,Bool.false_eq_true,ite_false] at ok ⊢
            cases enc : Frames.encoding p.atoms[i]!.data.data start with
            | error => simp [enc] at ok
            | ok encoding =>
              simp only [enc] at ok ⊢
              cases ext : Frames.extent p.atoms[i]!.data.data encoding (r.start+8) with
              | error => simp [ext] at ok
              | ok size =>
                simp only [ext,require] at ok ⊢
                cases whole : Case.whole p.link.source.files[f]!.sections[n]! with
                | false => simp [whole] at ok
                | true =>
                simp only [whole,ite_true] at ok ⊢
                by_cases z : (size == 0) = true
                · simp only [z,ite_true] at ok ⊢; cases ok; exact ⟨[],_,rfl,rfl,rfl⟩
                · simp only [z,Bool.false_eq_true,ite_false] at ok ⊢; cases ok; exact ⟨[_],_,rfl,rfl,rfl⟩
          · simp only [k,Bool.not_false,ite_true] at ok ⊢; cases ok; exact ⟨[],_,rfl,rfl,rfl⟩
        next => cases ok; exact ⟨[],_,rfl,rfl,rfl⟩
    next => cases ok

/-- A loop over the records that accepts each one goes through. -/
theorem walked {f : Frames.Record → HashMap Nat Frames.Record → Option (ForInStep (HashMap Nat Frames.Record))} (good : Described → Prop)
    (cie : ∀ r hs, r.cie = none → f r hs = some (.yield (hs.insert r.start r)))
    (fde : ∀ r hs start one, r.cie = some start → describedIn p kept i hs [r] = .ok one → (∀ d ∈ one, good d) → f r hs = some (.yield hs)) :
    ∀ (rs : List Frames.Record) (hs : HashMap Nat Frames.Record) (ds : List Described), describedIn p kept i hs rs = .ok ds → (∀ d ∈ ds, good d) →
      ∃ out, (forIn rs hs f : Option _) = some out
  | [], hs, _, _, _ => ⟨hs,rfl⟩
  | r :: rest, hs, ds, ok, all => by
    cases kind : r.cie with
    | none =>
      simp only [describedIn,kind] at ok
      obtain ⟨out,run⟩ := walked good cie fde rest _ ds ok all
      exact ⟨out,by rw [List.forIn_cons,cie r hs kind]; exact run⟩
    | some start =>
      obtain ⟨one,others,own,later,rfl⟩ := describedIn_cons kind ok
      obtain ⟨out,run⟩ := walked good cie fde rest hs others later fun d mem => all d (List.mem_append_right _ mem)
      exact ⟨out,by rw [List.forIn_cons,fde r hs start one kind own fun d mem => all d (List.mem_append_left _ mem)]; exact run⟩

theorem described_part (all : described p kept = .ok ds) {i : Nat} (lt : i < p.atoms.size) (named : Frames.named p.atoms[i]!.data = true) :
    ∃ rs own, Frames.records p.atoms[i]!.data = .ok rs ∧ describedIn p kept i {} rs.toList = .ok own ∧ ∀ d ∈ own, d ∈ ds := by
  have each : ∀ {f : Nat → Result (List Described)} {is : List Nat} {out : List (List Described)}, is.mapM f = .ok out → ∀ i ∈ is, ∃ own ∈ out, f i = .ok own := by
    intro f is
    induction is with
    | nil => intro _ _ i mem; cases mem
    | cons j is ih =>
      intro out ok i mem
      rw [List.mapM_cons] at ok
      cases one : f j with
      | error => simp [one,bind,Except.bind] at ok
      | ok own =>
        cases others : is.mapM f with
        | error => simp [one,others,bind,Except.bind] at ok
        | ok rest =>
          simp only [one,others,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
          subst ok
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨own,by simp,one⟩
          · obtain ⟨x,at_,is⟩ := ih others i mem
            exact ⟨x,by simp [at_],is⟩
  unfold described at all
  simp only [bind,Except.bind] at all
  split at all
  next => cases all
  next out ok =>
    cases all
    obtain ⟨own,mem,run⟩ := each ok i (List.mem_range.mpr lt)
    simp only [named,Bool.not_true,Bool.false_eq_true,ite_false] at run
    split at run
    next => cases run
    next rs read => exact ⟨rs,own,read,run,fun d h => List.mem_flatten.mpr ⟨own,mem,h⟩⟩

theorem describedIn_atom : ∀ (rs : List Frames.Record) (hs : HashMap Nat Frames.Record) (ds : List Described),
    describedIn p kept i hs rs = .ok ds → ∀ d ∈ ds, d.atom = i
  | [], _, _, ok, d, mem => by cases ok; cases mem
  | r :: rest, hs, ds, ok, d, mem => by
    cases kind : r.cie with
    | none =>
      simp only [describedIn,kind] at ok
      exact describedIn_atom rest _ ds ok d mem
    | some start =>
      obtain ⟨one,others,own,later,rfl⟩ := describedIn_cons kind ok
      rcases List.mem_append.mp mem with mem | mem
      · simp only [describedIn,kind,bind,Except.bind,pure,Except.pure] at own
        repeat' split at own
        all_goals first
          | cases own; done
          | (cases own; cases mem; done)
          | (cases own; rw [List.mem_singleton.mp mem])
      · exact describedIn_atom rest _ others later d mem

theorem frames_of_good {c : Case} {rows : Array Unwind.Row} {kept : Section → Bool} (keeps : ∀ s, c.places.base.contains s = true → kept s = true)
    (from_ : Nat) (ordered : Listing.ordered c rows = true) {ds : List Described} (all : described c.program kept = .ok ds)
    (good : ∀ d ∈ ds, from_ ≤ c.program.atoms[d.atom]!.file → Good c rows d) : c.frames rows from_ = true := by
  simp only [Listing.ordered,Bool.and_eq_true] at ordered
  unfold Case.frames
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',← Array.forIn_toList,ordered.1,ordered.2,guard,ite_true]
  have loop : ∀ {f : Nat → PUnit → Option (ForInStep PUnit)} (is : List Nat), (∀ i ∈ is, f i ⟨⟩ = some (.yield ⟨⟩)) →
      (forIn is PUnit.unit f : Option _) = some ⟨⟩ := by
    intro f is h
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.forIn_cons,h i (by simp)]; exact ih fun j mem => h j (by simp [mem])
  rw [loop]
  · rfl
  intro i mem
  have lt : i < c.program.atoms.size := by simpa [Std.Legacy.Range.size] using mem
  by_cases skip : (!Frames.named c.program.atoms[i]!.data || decide (c.program.atoms[i]!.file < from_)) = true
  · simp only [skip,ite_true]; rfl
  simp only [skip,Bool.false_eq_true,ite_false]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,not_or,Bool.not_eq_false,Nat.not_lt] at skip
  obtain ⟨rs,own,read,here,sub⟩ := described_part all lt skip.1
  have fine : ∀ d ∈ own, Good c rows d := fun d mem => good d (sub d mem) (by rw [describedIn_atom _ _ _ here d mem]; exact skip.2)
  simp only [read,Except.toOption,Option.bind_eq_bind,Option.bind_some]
  rw [Option.bind_eq_some_iff]
  refine Exists.imp (fun out run => ⟨run,rfl⟩) (walked (Good c rows) ?_ ?_ rs.toList {} own here fine)
  · intro r hs cie
    simp only [cie]; rfl
  · intro r hs start one fde part ok
    simp only [describedIn,fde,bind,Except.bind,pure,Except.pure] at part
    simp only [fde]
    split at part
    next header head =>
      simp only [head,Option.bind_some]
      cases sub : r.subject with
      | error => simp [sub] at part
      | ok subject =>
        simp only [sub,Option.bind_some,Case.place] at part ⊢
        split at part
        next f n off place =>
          have place' : c.link.place (c.link.key c.program.atoms[i]!.file subject.symbol) = .inside f n off := place
          simp only [place']
          cases home : c.home (f,n) off with
          | none => rfl
          | some base =>
            obtain ⟨start_,is,rfl⟩ : ∃ s, c.places.base[(f,n)]? = some s ∧ s+off = base := by
              simpa [Case.home,Option.map_eq_some_iff] using home
            have k : kept (f,n) = true := keeps _ (by rw [HashMap.contains_eq_isSome_getElem?,is]; rfl)
            simp only [k,Bool.not_true,Bool.false_eq_true,ite_false] at part
            cases enc : Frames.encoding c.program.atoms[i]!.data.data start with
            | error => simp [enc] at part
            | ok encoding =>
              simp only [enc,Option.bind_some] at part ⊢
              cases ext : Frames.extent c.program.atoms[i]!.data.data encoding (r.start+8) with
              | error => simp [ext] at part
              | ok size =>
                simp only [ext,Option.bind_some,require] at part ⊢
                cases whole : Case.whole c.program.link.source.files[f]!.sections[n]! with
                | false => simp [whole] at part
                | true =>
                simp only [whole,ite_true] at part
                by_cases z : (size == 0) = true
                · simp only [z,ite_true]; rfl
                · simp only [z,Bool.false_eq_true,ite_false] at part ⊢
                  cases part
                  obtain ⟨a,code,written,headed,at_,some_,hit,alone⟩ := ok _ (List.mem_singleton.mpr rfl)
                  have same : (((start_+off : Nat) : Int)+subject.addend).toNat = code := by
                    unfold Listing.codeOf at at_
                    simp only [is] at at_
                    have at_ := Option.some.inj at_
                    change ((start_ : Int)+((off : Int)+subject.addend)).toNat = code at at_
                    omega
                  have table : (rows.size != 0) = true := by simpa using some_
                  simp only [Listing.written,Except.toOption,fde,bind,guard,Option.isSome_iff_exists,Option.bind_eq_some_iff] at written
                  obtain ⟨_,_,start',first,rules,_,one_,back,far,_,two_,_⟩ := written
                  cases Option.some.inj start'
                  have passes : ∀ {b : Bool} {u : Unit}, (if b = true then pure () else failure : Option Unit) = some u → b = true := by
                    intro b _ h; cases b <;> first | rfl | cases h
                  simp only [Listing.headed,far,Option.any_some] at headed
                  simp only [same,hit,alone,table,rules,passes one_,far,passes two_,headed,beq_self_eq_true,Bool.and_self,ite_true,
                    Option.bind_some,pure]
        next no =>
          split
          next f n off place => exact absurd place (no f n off)
          next => rfl
    next => cases part

/-- What 127 owes about a file follows from `Lists` and `Tidy`. -/
theorem delivers_of_lists {c : Case} {kept : Section → Bool} (keeps : ∀ s, c.places.base.contains s = true → kept s = true) {ds : List Described}
    (all : described c.program kept = .ok ds) {l : Listing} (lists : l.Lists c ds) (tidy : l.Tidy c) : LinkReference.Equivalence.Delivers .unwinding c := by
  simp only [Listing.Lists,Listing.conditions,List.forall_mem_cons] at lists
  obtain ⟨places,records,indexed,registered,_⟩ := lists
  replace places : l.length = ds.length := by simpa using places
  replace records : ∀ x ∈ ds.zip l, Listing.written c x.1 x.2 = true := List.all_eq_true.mp records
  have paired : ∀ d ∈ ds, ∃ a, (d,a) ∈ ds.zip l := by
    intro d mem
    obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem mem
    exact ⟨l[n]'(by omega),List.mem_iff_getElem.mpr ⟨n,by simp; omega,by simp⟩⟩
  have headed : ∀ x ∈ ds.zip l, Listing.headed c x.2 = true := fun x mem => tidy.headers _ (List.of_mem_zip mem).2
  have unwinds : c.unwinds = true := by
    simp only [Case.unwinds,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    simp only [Listing.indexed,Listing.registered,Bool.or_eq_true,Bool.not_eq_true'] at indexed registered
    refine ⟨?_,?_⟩
    · refine (Decidable.em (c.options.frameHeader = true)).elim (fun asks => ?_) fun no => .inl (by simpa using no)
      refine indexed.imp id fun h => ?_
      split at h
      next a rows table =>
        simp only [table]
        refine frames_of_good keeps 0 (tidy.table a rows asks table) all fun d mem _ => ?_
        obtain ⟨a,both⟩ := paired d mem
        exact good_of_found h records headed _ both
      next table =>
        simp only [table]
        refine frames_of_good keeps 0 (by simp [Listing.ordered]) all fun d mem _ => ?_
        obtain ⟨a,both⟩ := paired d mem
        rw [List.isEmpty_iff.mp h] at both
        cases both
    · refine (Decidable.em (c.options.static = true)).elim (fun asks => ?_) fun no => .inl (by simpa using no)
      refine registered.imp id fun h => ?_
      rw [List.all_eq_true] at h ⊢
      intro x mem
      have := h x mem
      simp only [Bool.or_eq_true,Bool.not_eq_true',Option.any_eq_true] at this ⊢
      refine this.imp id fun ⟨rows,listing,found⟩ => ⟨rows,listing,frames_of_good keeps _ (tidy.registered _ rows asks listing) all fun d mem from_ => ?_⟩
      obtain ⟨a,both⟩ := paired d mem
      exact good_of_found found (fun x h => records x (List.mem_filter.mp h).1) (fun x h => headed x (List.mem_filter.mp h).1) _ (List.mem_filter.mpr ⟨both,by simpa using from_⟩)
  intro x mem own
  simp only [Case.conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' rcases mem with rfl | mem
  all_goals first
    | exact unwinds
    | (simp [LinkReference.Equivalence.owner,LinkReference.Equivalence.owners,List.lookup] at own; done)

/-- The same for the claim. The layout gives an address only to sections that are kept. The inputs can be read,
and no two records are for the same code. `tidy` is not part of `UnwindClaim` yet. -/
theorem UnwindClaim.delivers {γ : Type} {measure zone Before Rest write listing} (claim : @UnwindClaim γ measure zone Before Rest write listing)
    (reads : ∀ p kept own sizes w s, Before p kept own sizes w s → (∃ ds, described p kept = .ok ds ∧ separate ds = true) ∧ ∀ s, w.base.contains s = true → kept s = true)
    {p : Selection} {kept : Section → Bool} {own : γ} {sizes : Nat × Nat} {w : Places} {s : Spots} {old new : ByteArray} {f : File}
    (size : measure p kept own = some sizes) (before : Before p kept own sizes w s) (wrote : write p kept own w s old = some new)
    (same : Same (zone p own w) new f.bytes) (rest : Rest p w f.bytes) (opened : File.open f.bytes w.startup = .ok f)
    (tidy : (listing p kept w).Tidy ⟨p,w,f⟩) : LinkReference.Equivalence.Delivers .unwinding ⟨p,w,f⟩ := by
  obtain ⟨⟨ds,all,apart⟩,keeps⟩ := reads _ _ _ _ _ _ before
  exact delivers_of_lists (c := ⟨p,w,f⟩) keeps all (claim.lists _ _ _ _ _ _ _ _ _ _ size before wrote same rest opened all apart) tidy

#print axioms delivers_of_lists
#print axioms UnwindClaim.delivers
end SystemLink.Stages
