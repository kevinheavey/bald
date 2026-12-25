import LinkMovedRows
import LinkTlsRows
import LinkReferenceMoved
import LinkReferencePartSites

/-! If the reference links the prepared copy of a file, the relocations of the file itself have types that a linker of static programs
knows: each has one that the reference keeps or belongs to a thread-local access that it makes shorter. -/
namespace LinkReference.TlsLower
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

/-- Two views of one section, before and after its file was edited. -/
structure Alike (v w : View) : Prop where
  read : ∀ p n, v.read p n = w.read p n
  size : v.text.size = w.text.size

/-- The same relocation in both files. The calls of the first one are calls in the second. -/
structure Twin (v w : View) (r q : Record) : Prop where
  offset : q.offset = r.offset
  code : q.code = r.code
  addend : q.addend = r.addend
  calls : v.symbol r resolver = true → w.symbol q resolver = true

theorem Alike.before {v w : View} (h : Alike v w) : v.before = w.before := by
  funext p n; simp only [View.before,h.read]

theorem Alike.after {v w : View} (h : Alike v w) : v.after = w.after := by
  funext p n; simp only [View.after,h.read,h.size]

theorem pair_alike {gap : Option Nat} {v w : View} (h : Alike v w) {x y x' y' : Row} (one : Twin v w x.record x'.record) (two : Twin v w y.record y'.record)
    {c : Change} (made : pair gap v x y = some c) : ∃ c', pair gap w x' y' = some c' := by
  have calls : v.symbol y.record resolver = true := by
    cases no : v.symbol y.record resolver with
    | true => rfl
    | false =>
      unfold pair at made
      simp only [no,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false,guard,bind,failure] at made
      repeat' split at made
      all_goals simp at made
  have calls' := two.calls calls
  unfold pair at made ⊢
  simp only [h.before,h.after,h.size,one.offset,one.code,one.addend,two.offset,two.code,two.addend,calls,calls'] at made ⊢
  generalize ok : (x.record.addend == minusFour) = low at made ⊢
  cases low with
  | false => simp [guard,bind,failure] at made
  | true =>
  split at made
  all_goals
    rename_i e
    try dsimp only
  · generalize (gdForm (w.before x.record.offset 4) (w.after x.record.offset 15)).or (gdForm (w.before x.record.offset 3) (w.after x.record.offset 15)) = form at made ⊢
    cases form with
    | none => simp [guard,bind,pure] at made
    | some form =>
      simp only [guard,bind,pure,ite_true,Option.bind_some] at made ⊢
      split at made
      · rename_i fits; exact ⟨_,by rw [ite_eq_left fits]; rfl⟩
      · simp [failure] at made
  · generalize (gap.elim ldForm subForm) (w.before x.record.offset 3) (w.after x.record.offset 15) = form at made ⊢
    cases form with
    | none => simp [guard,bind,pure] at made
    | some form =>
      simp only [guard,bind,pure,ite_true,Option.bind_some] at made ⊢
      split at made
      · rename_i fits; exact ⟨_,by rw [ite_eq_left fits]; rfl⟩
      · simp [failure] at made
  · simp [guard,bind,pure] at made

theorem single_alike {gap : Option Nat} {v w : View} (h : Alike v w) {x x' : Row} (one : Twin v w x.record x'.record)
    {c : Change} (made : single gap v x = some c) : ∃ c', single gap w x' = some c' := by
  unfold single at made ⊢
  simp only [h.before,h.read,h.size,one.offset,one.code,one.addend] at made ⊢
  split at made
  all_goals try (rename_i e; simp only [e])
  iterate 3 (
    simp only [guard,bind,pure] at made ⊢
    split at made
    · rename_i fits; exact ⟨_,by rw [ite_eq_left fits]; rfl⟩
    · simp [failure] at made)
  · simp only [guard,bind,pure] at made ⊢
    split at made
    · rename_i fits
      simp only [fits,ite_true,Option.bind_some,Functor.map,Option.map_eq_some_iff] at made ⊢
      obtain ⟨f,form,_⟩ := made
      exact ⟨_,f,form,rfl⟩
    · simp [failure] at made

/-- `new` gives the relocation of the first file for one of the second. -/
theorem handled_alike {gap : Option Nat} {v w : View} (h : Alike v w) {good : Nat → Prop} (new : Record → Record) {rs : List Row} (all : Handled gap v good rs) :
    ∀ {qs : List Row}, qs.map (fun q => new q.record) = rs.map Row.record → (∀ q ∈ qs, Twin v w (new q.record) q.record) → Handled gap w good qs := by
  induction all with
  | nil => intro qs eq _; rw [List.map_eq_nil_iff.mp eq]; exact .nil
  | plain ok _ ih =>
    intro qs eq same
    obtain ⟨q,qs,rfl,one,rest⟩ := List.map_eq_cons_iff.mp eq
    have twin := same q List.mem_cons_self
    rw [one] at twin
    exact .plain (by rw [twin.code]; exact ok) (ih rest fun r m => same r (List.mem_cons_of_mem _ m))
  | alone made _ ih =>
    intro qs eq same
    obtain ⟨q,qs,rfl,one,rest⟩ := List.map_eq_cons_iff.mp eq
    have twin := same q List.mem_cons_self
    rw [one] at twin
    obtain ⟨_,made⟩ := single_alike h twin made
    exact .alone made (ih rest fun r m => same r (List.mem_cons_of_mem _ m))
  | pair made _ ih =>
    intro qs eq same
    obtain ⟨q,qs,rfl,one,rest⟩ := List.map_eq_cons_iff.mp eq
    obtain ⟨q',qs,rfl,two,last⟩ := List.map_eq_cons_iff.mp rest
    have twin := same q List.mem_cons_self
    have next := same q' (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [one] at twin
    rw [two] at next
    obtain ⟨_,made⟩ := pair_alike h twin next made
    exact .pair made (ih last fun r m => same r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))

theorem handled_append {gap : Option Nat} {v : View} {good : Nat → Prop} {xs ys : List Row} (one : Handled gap v good xs) (two : Handled gap v good ys) :
    Handled gap v good (xs ++ ys) := by
  induction one with
  | nil => exact two
  | plain ok _ ih => exact .plain ok ih
  | alone made _ ih => exact .alone made ih
  | pair made _ ih => exact .pair made ih

theorem handled_plain {gap : Option Nat} {v : View} {good : Nat → Prop} {xs : List Row} (all : ∀ x ∈ xs, good x.record.code) : Handled gap v good xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .plain (all x List.mem_cons_self) (ih fun y m => all y (List.mem_cons_of_mem _ m))

/-- The accesses that a linker changes on their own and whose symbol it needs. -/
def alone : List Nat := [22,34,44,45,50]

/-- What the reader checks of a relocation after the TLS stage. -/
structure Fine (v : View) (r : Record) : Prop where
  code : r.code ∉ 19 :: 20 :: alone
  inside : r.offset ≤ v.text.size
  thread : r.code = 23 ∨ r.code = 18 → v.file.symbols[r.symbol]?.any (·.kind == 6) = true

/-- What this says about the relocation before. The symbol is thread-local, or has a name and no definition here. -/
structure Safe (v : View) (r : Record) : Prop where
  inside : r.offset ≤ v.text.size
  call : r.code = 19 ∨ r.code = 20 → r.offset + 4 ≤ v.text.size
  thread : r.code ∈ alone → v.file.symbols[r.symbol]?.any (fun s => s.kind == 6 || s.sect == 0 && !s.name.isEmpty) = true

theorem fine_safe {v : View} {r : Record} (h : Fine v r) : Safe v r :=
  ⟨h.inside,fun c => absurd (by rcases c with c | c <;> simp [c]) h.code,fun c => absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ c)) h.code⟩

private theorem moved_field {f : Form} : (∀ {l}, ieForm l = some f → f.imm.isSome) ∧ (∀ {l}, descForm l = some f → f.imm.isSome) ∧
    (∀ {o l}, apxForm o l = some f → f.imm.isSome) ∧ ∀ {l}, evexForm l = some f → f.imm.isSome := by
  refine ⟨fun {l} h => ?_,fun {l} h => ?_,fun {o l} h => ?_,fun {l} h => ?_⟩
  · unfold ieForm at h
    split at h
    · simp only [bind,Option.bind_eq_some_iff,pure] at h
      obtain ⟨_,_,_,_,h⟩ := h
      split at h
      · cases h; rfl
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_,_,h⟩ := h
      split at h <;> cases h <;> rfl
    · cases h
  · unfold descForm at h
    split at h
    · simp only [bind,Option.bind_eq_some_iff,pure] at h
      obtain ⟨_,_,_,_,h⟩ := h; cases h; rfl
    · cases h
  · unfold apxForm at h
    split at h
    · simp only [bind,Option.bind_eq_some_iff,pure] at h
      obtain ⟨_,_,_,_,h⟩ := h; cases h; rfl
    · cases h
  · unfold evexForm at h
    split at h
    · simp only [bind,Option.bind_eq_some_iff,pure] at h
      obtain ⟨_,_,_,_,h⟩ := h; cases h; rfl
    · cases h

private theorem symbol_named {v : View} {r : Record} {n : List Nat} (some_ : n ≠ []) (h : v.symbol r n = true) :
    v.file.symbols[r.symbol]?.any (fun s => s.kind == 6 || s.sect == 0 && !s.name.isEmpty) = true := by
  unfold View.symbol at h
  rw [Option.any_eq_true] at h ⊢
  obtain ⟨s,at_,h⟩ := h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨s,at_,?_⟩
  rw [h.1,h.2]
  cases n with
  | nil => exact absurd rfl some_
  | cons => simp

private theorem single_safe {v : View} {x : Row} {c : Change} (made : single none v x = some c) (fine : ∀ r ∈ c.rows, Fine v r.record) : Safe v x.record := by
  have needs := single_needs made
  have thread : x.record.code ∈ alone → v.file.symbols[x.record.symbol]?.any (fun s => s.kind == 6 || s.sect == 0 && !s.name.isEmpty) = true := by
    intro code
    unfold single at made
    dsimp only at made
    split at made
    · rename_i e; rw [e] at code; exact absurd code (by decide)
    · rename_i e; rw [e] at code; exact absurd code (by decide)
    · rename_i e; rw [e] at code; exact absurd code (by decide)
    · simp only [bind,Option.bind_eq_some_iff,Functor.map,Option.map_eq_some_iff] at made
      obtain ⟨_,_,f,form,rfl⟩ := made
      have field : f.imm.isSome := by
        split at form
        · exact moved_field.1 form
        · exact moved_field.2.1 form
        · exact moved_field.2.2.1 form
        · exact moved_field.2.2.1 form
        · exact moved_field.2.2.2 form
        · cases form
      obtain ⟨i,is⟩ := Option.isSome_iff_exists.mp field
      rw [is] at fine
      dsimp only at fine
      split at fine
      · rename_i base; exact symbol_named (by decide) base
      · have := (fine _ List.mem_cons_self).thread (.inl rfl)
        change v.file.symbols[x.record.symbol]?.any (·.kind == 6) = true at this
        rw [Option.any_eq_true] at this ⊢
        obtain ⟨s,at_,h⟩ := this
        exact ⟨s,at_,by rw [h]; rfl⟩
  rcases needs with e | e | ⟨e,bytes⟩ | ⟨_,fits,forms⟩
  · have : c.rows = [{x with record := {x.record with code := 23}}] := by
      unfold single at made
      dsimp only at made
      rw [e] at made
      simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at made
      obtain ⟨_,_,rfl⟩ := made; rfl
    rw [this] at fine
    exact ⟨(fine _ List.mem_cons_self).inside,fun no => by omega,thread⟩
  · have : c.rows = [{x with record := {x.record with code := 18}}] := by
      unfold single at made
      dsimp only at made
      rw [e] at made
      simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at made
      obtain ⟨_,_,rfl⟩ := made; rfl
    rw [this] at fine
    exact ⟨(fine _ List.mem_cons_self).inside,fun no => by omega,thread⟩
  · refine ⟨?_,fun no => by omega,thread⟩
    unfold View.read at bytes
    split at bytes
    · omega
    · cases bytes
  · exact ⟨by omega,fun no => by omega,thread⟩

private theorem pair_safe {v : View} {x y : Row} {c : Change} (made : pair none v x y = some c) : Safe v x.record ∧ Safe v y.record := by
  obtain ⟨f,c',form,at_,code,_,_,fits⟩ := pair_needs made
  have long : x.record.offset + c'.delta + 4 ≤ v.text.size := by
    have : f.code.length = f.back + c'.delta + (if c' = largeCallee then 13 else 4) := by
      rcases form with ⟨_,form⟩ | ⟨_,form⟩
      · rcases Option.or_eq_some_iff.mp form with form | ⟨_,form⟩ <;> exact gd_length form
      · exact ld_length form
    split at this <;> omega
  have callee : y.record.code ∉ 19 :: 20 :: alone := by
    have : c'.codes = [2,4] ∨ c'.codes = [9,41] ∨ c'.codes = [31] := by
      have gd {b a} (h : gdForm b a = some (f,c')) : c'.codes = [2,4] ∨ c'.codes = [9,41] ∨ c'.codes = [31] := by
        unfold gdForm at h
        dsimp only at h
        repeat' split at h
        all_goals first | (cases h; first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)) | cases h
      rcases form with ⟨_,form⟩ | ⟨_,form⟩
      · rcases Option.or_eq_some_iff.mp form with form | ⟨_,form⟩ <;> exact gd form
      · unfold ldForm at form
        repeat' split at form
        all_goals first | (cases form; first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)) | cases form
    intro no
    rcases this with h | h | h <;> rw [h] at code <;> revert no <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at code <;>
      first | (rcases code with e | e <;> rw [e] <;> decide) | (rw [code]; decide)
  refine ⟨⟨by omega,fun _ => by omega,fun no => ?_⟩,⟨by omega,fun no => absurd (by rcases no with e | e <;> simp [e]) callee,
    fun no => absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ no)) callee⟩⟩
  rcases form with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] at no <;> exact absurd no (by decide)

/-- **What the reader checks after the TLS stage also bounds the rows before it.** -/
theorem safe_rows {v : View} : ∀ {rs : List Row}, (∀ r ∈ rewritten none v rs, Fine v r.record) → ∀ x ∈ rs, Safe v x.record
  | x::y::rest,all => by
    unfold rewritten at all
    cases p : TlsLower.pair none v x y with
    | some c =>
      rw [p] at all
      intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (pair_safe p).1
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (pair_safe p).2
      · exact safe_rows (fun r m => all r (List.mem_append_right _ m)) r mem
    | none =>
      rw [p] at all
      intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · cases s : single none v r with
        | some c => rw [s] at all; exact single_safe s fun q m => all q (List.mem_append_left _ m)
        | none => rw [s] at all; exact fine_safe (all r (List.mem_append_left _ (by simp)))
      · exact safe_rows (rs := y::rest) (fun r m => all r (List.mem_append_right _ m)) r mem
  | [x],all => by
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    cases s : single none v r with
    | some c => simp only [rewritten,s] at all; exact single_safe s all
    | none => exact fine_safe (all r (by simp [rewritten,s]))
  | [],_ => fun _ no => nomatch no

/-- The rows of a table before the TLS stage, if they are good after it. -/
theorem lower_undone {b out : ByteArray} {f g : FileInfo} (ok : lower b f none = .ok (out,g)) {t s : Section}
    (mt : t ∈ f.sections.toList) (kind : t.kind = 4) (stride : t.stride = 24) (fits : t.start+t.size ≤ b.size)
    (target : f.sections[t.info]? = some s) (loaded : s.flags &&& 2 ≠ 0) {good : Nat → Prop}
    (all : ∀ i < t.size/24, good (StaticRelocations.row out (t.start+24*i)).code ∧ Fine ⟨b,f,s⟩ (StaticRelocations.row out (t.start+24*i))) :
    Handled none ⟨b,f,s⟩ good (rowsAt b t) ∧ ∀ x ∈ rowsAt b t, Safe ⟨b,f,s⟩ x.record := by
  have rows := lower_rows ok mt kind stride fits target loaded
  have places : ∀ r ∈ results b f none t s, ∃ i < t.size/24, r.pos = t.start+24*i := by
    intro r mem
    have : r.pos ∈ (rowsAt b t).map Row.pos := by
      unfold results at mem
      split at mem
      · rw [← rewritten_places none ⟨b,f,s⟩]; exact List.mem_map_of_mem mem
      · exact List.mem_map_of_mem mem
    simp only [rowsAt,List.map_map,List.mem_map,List.mem_range,Function.comp_apply] at this
    obtain ⟨i,lt,eq⟩ := this
    exact ⟨i,lt,eq.symm⟩
  have good_ : ∀ r ∈ results b f none t s, good r.record.code ∧ Fine ⟨b,f,s⟩ r.record := by
    intro r mem
    obtain ⟨i,lt,eq⟩ := places r mem
    rw [← rows r mem,eq]
    exact all i lt
  unfold results at good_
  split at good_
  · exact ⟨handled fun r m => (good_ r m).1,safe_rows fun r m => (good_ r m).2⟩
  · exact ⟨handled_plain fun r m => (good_ r m).1,fun r m => fine_safe (good_ r m).2⟩

end LinkReference.TlsLower

namespace LinkReference.Edited
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

/-- All relocations of one section, with their addends. -/
def rowsFor (b : ByteArray) (f : FileInfo) (s : Section) : Option (List Record) := do
  return (← (tablesFor f s).mapM (rowsIn b f)).flatten

private theorem listed_rows {k : Section → Option (List Record)} (n : Nat) : ∀ {l : List Section} {xs : List (Nat × List Record)},
    l.mapM (fun t => do return (t.info,← k t)) = some xs → (do return (← (l.filter (·.info == n)).mapM k).flatten) = some (rowsAt xs n)
  | [], xs, ok => by cases ok; rfl
  | x::l, xs, ok => by
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,⟨y,one,rfl⟩,rest,two,rfl⟩ := ok
    have more := listed_rows n (l := l) two
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at more
    obtain ⟨zs,at_,eq⟩ := more
    by_cases h : x.info = n
    · simp [h,one,at_,rowsAt,eq]
    · simp [h,at_,rowsAt,eq]

/-- The list of all tables has those of a section. -/
theorem relocated_for {b : ByteArray} {f : FileInfo} {xs : List (Nat × List Record)} (ok : relocated b f = some xs) {s : Section}
    (at_ : f.sections[s.index]? = some s) (on : patched b f s = true) : rowsFor b f s = some (rowsAt xs s.index) := by
  have := listed_rows s.index (Option.filter_eq_some_iff.mp ok).1
  rw [List.filter_filter] at this
  unfold rowsFor tablesFor
  rw [← this]
  congr 2
  refine List.filter_congr fun t _ => ?_
  by_cases h : t.info = s.index
  · simp [h,at_,on]
  · simp only [beq_false_of_ne h,Bool.false_and]

/-- One step of the preparation. -/
structure Step (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
  moved : Moved [] b new f g place symbol
  rows : Rows b new f g place symbol
  names : ∀ i s, f.symbols[i]? = some s → ∃ t, g.symbols[symbol i]? = some t ∧ t.name = s.name ∧ (t.sect = 0 → s.sect = 0 ∨ s.name = [])

private theorem read_extract {b c : ByteArray} {s t : Nat} {n : Nat} (one : t+n ≤ c.size) (two : s+n ≤ b.size) (same : c.extract t (t+n) = b.extract s (s+n))
    (p k : Nat) (inside : p+k ≤ n) : Relr.Store.read (Relr.Elf.bytes c) (t+p) k = Relr.Store.read (Relr.Elf.bytes b) (s+p) k := by
  have at_ (i : Nat) (lt : i < n) : Relr.Elf.bytes c (t+i) = Relr.Elf.bytes b (s+i) := by
    unfold Relr.Elf.bytes
    rw [dite_eq_left (show t+i < c.size by omega),dite_eq_left (show s+i < b.size by omega)]
    have := congrArg (fun x : ByteArray => x.data[i]?) same
    simp only [ByteArray.data_extract,Array.getElem?_extract] at this
    rw [ite_eq_left (by simp only [ByteArray.size] at one; omega),ite_eq_left (by simp only [ByteArray.size] at two; omega)] at this
    rw [Array.getElem?_eq_getElem (by simp only [ByteArray.size] at one; omega),Array.getElem?_eq_getElem (by simp only [ByteArray.size] at two; omega)] at this
    exact congrArg UInt8.toNat (Option.some.inj this)
  unfold Relr.Store.read
  refine List.map_congr_left fun i mem => ?_
  have := at_ (p+i) (by have := List.mem_range.mp mem; omega)
  simpa only [Nat.add_assoc] using this

theorem relocated_inside {b : ByteArray} {f : FileInfo} {xs : List (Nat × List Record)} (ok : relocated b f = some xs) (n : Nat) :
    ∀ r ∈ rowsAt xs n, r.symbol < f.symbols.size := by
  intro r mem
  obtain ⟨x,mx,mr⟩ := List.mem_flatMap.mp mem
  have := List.all_eq_true.mp (Option.filter_eq_some_iff.mp ok).2 x (List.mem_filter.mp mx).1
  simpa using List.all_eq_true.mp this r mr

theorem patched_facts {b : ByteArray} {f : FileInfo} {s : Section} (on : patched b f s = true) :
    s.flags &&& 2 ≠ 0 ∧ s.kind ≠ 8 ∧ lasting s = true ∧ unwinds b f s = false := by
  unfold patched at on
  simpa [and_assoc] using on

/-- The section of the edited file is of the same sort. -/
theorem Step.place {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (step : Step b new f g place symbol) {s : Section}
    (ms : s ∈ f.sections.toList) (on : patched b f s = true) : ∃ t, g.sections[place s.index]? = some t ∧ t.index = place s.index ∧ patched new g t = true := by
  obtain ⟨loaded,full,ls,plain⟩ := patched_facts on
  obtain ⟨t,at_,eq,keep⟩ := step.moved.kept s ms ls
  refine ⟨t,at_,eq,?_⟩
  have lt := keeps_lasting keep
  unfold keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  unfold patched
  rw [keep.1.1.1.2,keep.1.1.1.1.2,keep.1.2,lt,plain]
  simp [loaded,full]

/-- The relocations of this section can be scanned. -/
def Served (good : Nat → Prop) (b : ByteArray) (f : FileInfo) (s : Section) : Prop :=
  ∃ rs, rowsFor b f s = some rs ∧ TlsLower.Handled none ⟨b,f,s⟩ good (rs.map (TlsLower.Row.mk 0)) ∧ ∀ r ∈ rs, TlsLower.Safe ⟨b,f,s⟩ r

theorem Step.rowsFor {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (step : Step b new f g place symbol) (old : readInfoAs 8 1 b = .ok f)
    {s t : Section} (ms : s ∈ f.sections.toList) (on : patched b f s = true) (at_ : g.sections[place s.index]? = some t) :
    ∃ rs, Edited.rowsFor b f s = some rs ∧ Edited.rowsFor new g t = some (rs.map (renamed symbol)) ∧ ∀ r ∈ rs, r.symbol < f.symbols.size := by
  obtain ⟨t',at',eq,on'⟩ := step.place ms on
  obtain rfl := Option.some.inj (at_.symm.trans at')
  obtain ⟨xs,ys,one,two,same⟩ := step.rows.rows
  have here : f.sections[s.index]? = some s := by
    obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp ms
    rw [Array.getElem?_toList] at h
    rw [read_sections old h]; exact h
  exact ⟨_,relocated_for one here on,by rw [relocated_for two (by rw [eq]; exact at_) on',eq,same s ms on],relocated_inside one _⟩

/-- **If the relocations of a section can be scanned after a step, they could be before.** -/
theorem Step.back {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (step : Step b new f g place symbol) (old : readInfoAs 8 1 b = .ok f)
    (next : readInfoAs 8 1 new = .ok g) {good : Nat → Prop} {s t : Section} (ms : s ∈ f.sections.toList) (on : patched b f s = true)
    (at_ : g.sections[place s.index]? = some t) (served : Served good new g t) : Served good b f s := by
  obtain ⟨rs,one,two,inside⟩ := step.rowsFor old ms on at_
  obtain ⟨_,there,all,safe⟩ := served
  obtain rfl := Option.some.inj (two.symm.trans there)
  have size : t.size = s.size := by
    obtain ⟨t',at',size,_⟩ := step.rows.code s ms on
    rwa [Option.some.inj (at_.symm.trans at')]
  refine ⟨rs,one,TlsLower.handled_alike ?_ (renamed symbol) all (by simp [Function.comp_def]) fun q mq => ?_,fun r mr => ?_⟩
  rotate_right
  · have after := safe _ (List.mem_map_of_mem mr)
    refine ⟨size ▸ after.inside,fun c => size ▸ after.call c,fun c => ?_⟩
    have thread := after.thread c
    have few := inside r mr
    obtain ⟨y,row,name,stays⟩ := step.names _ _ (Array.getElem?_eq_getElem few)
    obtain ⟨y',row',info,_⟩ := step.moved.symbol_home old (Array.getElem?_eq_getElem few)
    obtain rfl := Option.some.inj (row.symm.trans row')
    simp only [renamed,row,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at thread
    simp only [Array.getElem?_eq_getElem few,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff]
    refine thread.imp (fun h => ?_) fun h => ⟨(stays h.1).resolve_right fun none_ => h.2 (name.trans none_),fun none_ => h.2 (name.trans none_)⟩
    unfold Objects.Symbol.kind at h ⊢
    rw [← info]; exact h
  · obtain ⟨t',at',eq,on'⟩ := step.place ms on
    obtain rfl := Option.some.inj (at_.symm.trans at')
    obtain ⟨t',at',size,same⟩ := step.rows.code s ms on
    obtain rfl := Option.some.inj (at_.symm.trans at')
    obtain ⟨_,full,ls,_⟩ := patched_facts on
    obtain ⟨_,full',lt,_⟩ := patched_facts on'
    have fits := (read_shape old).2 s ms (lasting_index ls) full
    have fits' := (read_shape next).2 t (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) (lasting_index lt) full'
    refine ⟨fun p n => ?_,size⟩
    unfold TlsLower.View.read
    dsimp only
    rw [size] at same fits' ⊢
    split
    · exact read_extract fits' fits same p n ‹_›
    · rfl
  · obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mq
    refine ⟨rfl,rfl,rfl,fun call => ?_⟩
    have few := inside r mr
    obtain ⟨y,row,name,stays⟩ := step.names _ _ (Array.getElem?_eq_getElem few)
    simp only [TlsLower.View.symbol,renamed,row,Option.any_some,Bool.and_eq_true,beq_iff_eq] at call
    simp only [TlsLower.View.symbol,Array.getElem?_eq_getElem few,Option.any_some,Bool.and_eq_true,beq_iff_eq]
    refine ⟨(stays call.1).resolve_right fun none_ => ?_,name.symm.trans call.2⟩
    rw [← name,call.2] at none_
    exact absurd none_ (by decide)

end LinkReference.Edited

namespace LinkReference.Edited
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

private theorem mem_at {f : FileInfo} {n : Nat} {t : Section} (at_ : f.sections[n]? = some t) : t ∈ f.sections.toList := by
  rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_

private theorem at_mem {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) {t : Section} (mt : t ∈ f.sections.toList) : f.sections[t.index]? = some t := by
  obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp mt
  rw [Array.getElem?_toList] at h
  rw [read_sections read h]; exact h

private theorem steps {b new : ByteArray} {f g : FileInfo} (old : readInfoAs 8 1 b = .ok f) (next : readInfoAs 8 1 new = .ok g) (moved_ : moved b new = true)
    (rows : sameRows (placeIn (numbers f g)) (symbolIn f g) b new f g = true) (names : sameNames (symbolIn f g) f g = true) :
    Step b new f g (placeIn (numbers f g)) (symbolIn f g) :=
  let m := moved_sound moved_ old next
  ⟨m,sameRows_sound rows m.own,sameNames_sound names⟩

/-- The finishing stage. -/
theorem object_step {o : LinkFinish.Options} (plain : o.wrap.isEmpty = true) {name : String} {hide : Bool} {b : ByteArray} {s t : LinkFinish.Inputs} {new : Option ByteArray}
    (ok : (o.object name hide b).run s = .ok (new,t)) {f g : FileInfo} (old : readInfoAs 8 1 b = .ok f) (next : readInfoAs 8 1 (new.getD b) = .ok g) :
    new.getD b = b ∨ ∃ place symbol, Step b (new.getD b) f g place symbol := by
  rcases object_moved ok with rfl | ⟨c,rfl,checks⟩
  · exact .inl rfl
  · obtain ⟨moved_,rows⟩ := checks.2.2 plain
    unfold keptRows at rows
    rw [old,show readInfoAs 8 1 c = .ok g from next] at rows
    rw [Bool.and_eq_true] at rows
    exact .inr ⟨_,_,steps old next moved_ rows.1 rows.2⟩

/-- The expansion of packed tables. -/
theorem expand_step {b : ByteArray} {f : FileInfo} {x : ByteArray × FileInfo} (old : readInfoAs 8 1 b = .ok f) (ran : StaticRelocations.expand b f = .ok x) :
    x = (b,f) ∨ ∃ place symbol, Step b x.1 f x.2 place symbol := by
  unfold StaticRelocations.expand at ran
  dsimp only at ran
  split at ran
  · cases ran; exact .inl rfl
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,last,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,ok,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,rows,ran⟩ := bind_read ran
  cases ran
  have rows := checked rows
  rw [Bool.and_eq_true] at rows
  exact .inr ⟨_,_,steps old last (checked ok) rows.1 rows.2⟩

/-- The reader takes only tables of this form, and each row has a good type and passes its checks. -/
def Formed (good : Nat → Prop) (b : ByteArray) (f : FileInfo) (s : Section) : Prop :=
  ∀ t ∈ tablesFor f s, t.kind = 4 ∧ t.stride = 24 ∧ ∀ i < t.size/24, good (StaticRelocations.row b (t.start+24*i)).code ∧
    TlsLower.Fine ⟨b,f,s⟩ (StaticRelocations.row b (t.start+24*i))

private theorem formed_rows {good : Nat → Prop} {b : ByteArray} {f : FileInfo} {s : Section} (formed : Formed good b f s) :
    ∃ rs, rowsFor b f s = some rs ∧ ∀ r ∈ rs, good r.code ∧ TlsLower.Fine ⟨b,f,s⟩ r := by
  unfold rowsFor
  unfold Formed at formed
  generalize tablesFor f s = l at formed ⊢
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons t l ih =>
    obtain ⟨kind,stride,all⟩ := formed t List.mem_cons_self
    obtain ⟨rs,rest,more⟩ := ih fun u m => formed u (List.mem_cons_of_mem _ m)
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rest
    obtain ⟨xs,at_,rfl⟩ := rest
    refine ⟨_,by simp [rowsIn,kind,stride,at_]; rfl,fun r mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
      exact all i (List.mem_range.mp lt)
    · exact more r mem

/-- A name of a note that the linker makes itself. -/
def madeNote (n : List Nat) : Bool := n == LinkProperty.name || n == LinkNote.buildId

/-- The reader takes the relocations of this section, if the file takes part. -/
structure Counts (b : ByteArray) (f : FileInfo) (s : Section) : Prop where
  patched : patched b f s = true
  filled : s.size ≠ 0
  stays : s.flags &&& 0x80000000 = 0
  note : ¬(s.kind = 7 ∧ s.flags = 2 ∧ (called b f s).any madeNote = true)

private theorem moved_counts {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (m : Moved [] b new f g place symbol) {s : Section}
    (ms : s ∈ f.sections.toList) (c : Counts b f s) : ∃ t, g.sections[place s.index]? = some t ∧ t.index = place s.index ∧ Counts new g t := by
  obtain ⟨loaded,full,ls,plain⟩ := patched_facts c.patched
  obtain ⟨t,at_,eq,keep⟩ := m.kept s ms ls
  have lt := keeps_lasting keep
  have name := ((m.follows rfl).sections s ms ls t at_).1
  unfold keeps at keep
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,plain,Bool.false_eq_true,or_false] at keep
  obtain ⟨⟨⟨⟨⟨_,kind⟩,flags⟩,_⟩,unwound⟩,rest⟩ := keep
  refine ⟨t,at_,eq,?_,?_,by rw [flags]; exact c.stays,by rw [kind,flags,name]; exact c.note⟩
  · unfold Edited.patched
    rw [flags,kind,unwound,lt]
    simp [loaded,full]
  · rcases rest with group | ⟨size,_⟩
    · have := (m.groups s ms ls group t at_).size
      rw [this]; exact c.filled
    · rw [size]; exact c.filled

private theorem Step.all {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (step : Step b new f g place symbol) (old : readInfoAs 8 1 b = .ok f)
    (next : readInfoAs 8 1 new = .ok g) {good : Nat → Prop} (served : ∀ t ∈ g.sections.toList, Counts new g t → Served good new g t) :
    ∀ s ∈ f.sections.toList, Counts b f s → Served good b f s := by
  intro s ms c
  obtain ⟨t,at_,_,c'⟩ := moved_counts step.moved ms c
  exact step.back old next ms c.patched at_ (served t (mem_at at_) c')

private theorem formed_served {good : Nat → Prop} {b : ByteArray} {f : FileInfo} {s : Section} (formed : Formed good b f s) : Served good b f s := by
  obtain ⟨rs,at_,all⟩ := formed_rows formed
  refine ⟨rs,at_,TlsLower.handled_plain fun x mx => ?_,fun r mr => TlsLower.fine_safe (all r mr).2⟩
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mx
  exact (all r mr).1

/-- The renaming of versioned symbols. -/
private theorem rewrite_back {vs : List StaticVersion.Alias} {b : ByteArray} {f : FileInfo} {out : ByteArray} (old : readInfoAs 8 1 b = .ok f)
    (ran : StaticVersion.rewrite vs b f = .ok out) {g : FileInfo} (last : readInfoAs 8 1 out = .ok g) {good : Nat → Prop}
    (formed : ∀ t ∈ g.sections.toList, Counts out g t → Formed good out g t) : ∀ s ∈ f.sections.toList, Counts b f s → Formed good b f s := by
  unfold StaticVersion.rewrite at ran
  split at ran
  · cases ran
    obtain rfl := Except.ok.inj (old.symm.trans last)
    exact formed
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨g',read,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,ok,ran⟩ := bind_read ran
  obtain ⟨_,rows,ran⟩ := bind_read ran
  cases ran
  obtain rfl := Except.ok.inj (read.symm.trans last)
  have rows := checked rows
  rw [Bool.and_eq_true] at rows
  obtain ⟨rows,forms⟩ := rows
  have m := moved_sound (checked ok) old last
  have kept := sameRows_sound rows m.own
  intro s ms c
  obtain ⟨t,at_,eq,c'⟩ := moved_counts m ms c
  have at_ : g'.sections[placeIn (numbers f g') s.index]? = some t := at_
  have eq : t.index = placeIn (numbers f g') s.index := eq
  obtain ⟨rs,there,all⟩ := formed_rows (formed t (mem_at at_) c')
  obtain ⟨xs,ys,one,two,same⟩ := kept.rows
  have := relocated_for two (by rw [eq]; exact at_) c'.patched
  rw [there,eq,same s ms c.patched] at this
  have eq' := Option.some.inj this
  have own := relocated_for one (at_mem old ms) c.patched
  have size : t.size = s.size := by
    obtain ⟨t',at',size,_⟩ := kept.code s ms c.patched
    rwa [Option.some.inj (at_.symm.trans at')]
  have codes : ∀ r ∈ rowsAt xs s.index, good r.code ∧ TlsLower.Fine ⟨b,f,s⟩ r := fun r mr => by
    have after := all (renamed _ r) (by rw [eq']; exact List.mem_map_of_mem mr)
    refine ⟨after.1,after.2.code,size ▸ after.2.inside,fun c => ?_⟩
    have thread := after.2.thread c
    have few := relocated_inside one _ r mr
    obtain ⟨y,row,info,_⟩ := m.symbol_home old (Array.getElem?_eq_getElem few)
    have row : g'.symbols[symbolIn f g' r.symbol]? = some y := row
    simp only [renamed,row,Option.any_some,beq_iff_eq] at thread
    simp only [Array.getElem?_eq_getElem few,Option.any_some,beq_iff_eq]
    unfold Objects.Symbol.kind at thread ⊢
    rw [← info]; exact thread
  intro w mw
  obtain ⟨mw',info⟩ := List.mem_filter.mp mw
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  have form := List.all_eq_true.mp forms w mw'
  rw [info.2] at form
  simp only [Bool.not_true,Bool.false_or,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq] at form
  obtain ⟨u,here,⟨⟨kind,info'⟩,stride⟩,stay⟩ := form
  have mu : u ∈ tablesFor g' t := by
    refine List.mem_filter.mpr ⟨mem_at here,?_⟩
    unfold Section.relocations at info ⊢
    rw [kind,info.2,info',eq,← info.1,stay]
    simp
  obtain ⟨four,wide,_⟩ := formed t (mem_at at_) c' u mu
  refine ⟨kind.symm.trans four,stride.symm.trans wide,fun i lt => codes _ ?_⟩
  unfold rowsFor at own
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at own
  obtain ⟨zs,each,flat⟩ := own
  rw [← flat]
  have listed : ∀ {l : List Section} {zs : List (List Record)}, l.mapM (rowsIn b f) = some zs → w ∈ l → ∃ z ∈ zs, rowsIn b f w = some z := by
    intro l
    induction l with
    | nil => intro _ _ no; cases no
    | cons x l ih =>
      intro zs each mem
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at each
      obtain ⟨y,one,rest,two,rfl⟩ := each
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨y,List.mem_cons_self,one⟩
      · obtain ⟨z,mz,is⟩ := ih two mem
        exact ⟨z,List.mem_cons_of_mem _ mz,is⟩
  obtain ⟨z,mz,is⟩ := listed each mw
  refine List.mem_flatten.mpr ⟨z,mz,?_⟩
  unfold rowsIn at is
  rw [kind.symm.trans four,stride.symm.trans wide] at is
  simp only [beq_self_eq_true,ite_true,Option.some.injEq] at is
  rw [← is]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩

/-- The first section is empty. -/
private theorem read_null {b : ByteArray} {f : FileInfo} (ok : readInfoAs 8 1 b = .ok f) {s : Section} (ms : s ∈ f.sections.toList) (zero : s.index = 0) : s.kind = 0 := by
  unfold readInfoAs readInfoFor at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  generalize Array.map _ (Array.mk (List.range _)) = sections at ok
  simp only [beq_self_eq_true,ite_true,pure,Except.pure] at ok
  obtain ⟨_,extents,ok⟩ := bind_read ok
  have same : f.sections = sections := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_read ok
      exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
    split at ok
    · split at ok
      · obtain ⟨_,_,ok⟩ := bind_read ok
        obtain ⟨_,_,ok⟩ := bind_read ok
        exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
      · cases ok
    · cases ok
  rw [same] at ms
  have := List.all_eq_true.mp (checked extents) s ms
  simpa [zero] using this

private theorem numbers_own (f g : FileInfo) (same : g.sections = f.sections) (n : Nat) : (numbers f g).getD n 0 = 0 ∨ (numbers f g).getD n 0 = n := by
  unfold numbers
  rw [same,show ∀ l : List Section, l.zip l = l.map fun x => (x,x) from fun l => by induction l <;> simp_all]
  generalize f.sections.toList.filter lasting = l
  have : ∀ (l : List Section) (a : Array Nat), (a.getD n 0 = 0 ∨ a.getD n 0 = n) →
      (((l.map fun x => (x,x)).foldl (fun a (x : Section × Section) => a.set! x.1.index x.2.index) a).getD n 0 = 0 ∨
        ((l.map fun x => (x,x)).foldl (fun a (x : Section × Section) => a.set! x.1.index x.2.index) a).getD n 0 = n) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih =>
      intro a h
      refine ih _ ?_
      simp only [Array.set!_eq_setIfInBounds,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds] at h ⊢
      by_cases e : x.index = n
      · simp only [e,ite_true]
        split
        · exact .inr rfl
        · exact .inl rfl
      · simp only [e,ite_false]; exact h
  refine this l _ (.inl ?_)
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> rfl

/-- The TLS stage. -/
private theorem lower_back {b : ByteArray} {f : FileInfo} {x : ByteArray × FileInfo} (old : readInfoAs 8 1 b = .ok f)
    (ran : TlsLower.lower b f = .ok x) {good : Nat → Prop} (formed : ∀ t ∈ x.2.sections.toList, Counts x.1 x.2 t → Formed good x.1 x.2 t) :
    readInfoAs 8 1 x.1 = .ok x.2 ∧ ∀ s ∈ f.sections.toList, Counts b f s → Served good b f s := by
  obtain ⟨out,g⟩ := x
  have facts : readInfoAs 8 1 out = .ok g ∧ g.sections = f.sections ∧ g.symbols = f.symbols ∧ ∀ s ∈ f.sections.toList, Counts b f s → Counts out g s := by
    have whole := ran
    unfold TlsLower.lower at ran
    split at ran
    · cases ran; exact ⟨old,rfl,rfl,fun _ _ c => c⟩
    obtain ⟨_,_,ran⟩ := bind_read ran
    split at ran
    · obtain ⟨g',last,ran⟩ := bind_read ran
      obtain ⟨_,same,ran⟩ := bind_read ran
      obtain ⟨_,ok,ran⟩ := bind_read ran
      obtain ⟨_,_,ran⟩ := bind_read ran
      cases ran
      have same := checked same
      unfold TlsLower.same at same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      have eq : g.sections = f.sections := by
        have := same.1.2
        apply Array.toList_inj.mp
        refine (List.map_inj_right fun x y h => ?_).mp this
        cases x; cases y; simpa using h
      have marks : g.symbols = f.symbols := by
        have := same.2
        apply Array.toList_inj.mp
        refine (List.map_inj_right fun x y h => ?_).mp this
        cases x; cases y; simpa using h
      refine ⟨last,eq,marks,fun s ms c => ?_⟩
      have m := moved_sound (checked ok) old last
      obtain ⟨t,at_,place,c'⟩ := moved_counts m ms c
      have place : t.index = placeIn (numbers f g) s.index := place
      have at_ : g.sections[placeIn (numbers f g) s.index]? = some t := at_
      have own : placeIn (numbers f g) s.index = s.index := by
        unfold placeIn at place ⊢
        split
        · rfl
        · rename_i low
          rw [ite_eq_right low] at place
          rcases numbers_own f g eq s.index with zero | own
          · exact absurd (place.trans zero) (lasting_index (patched_facts c'.patched).2.2.1)
          · exact own
      rw [own,eq,at_mem old ms] at at_
      obtain rfl := Option.some.inj at_
      exact c'
    · cases ran
  obtain ⟨last,eq,marks,counts⟩ := facts
  refine ⟨last,fun s ms c => ?_⟩
  have formed := formed s (by rw [show (out,g).2.sections = f.sections from eq]; exact ms) (counts s ms c)
  have tables : tablesFor g s = tablesFor f s := by unfold tablesFor; rw [eq]
  unfold Formed at formed
  dsimp only at formed
  rw [tables] at formed
  have loaded := (patched_facts c.patched).1
  have sub : ∀ t ∈ tablesFor f s, t ∈ f.sections.toList ∧ t.info = s.index := fun t mt => by
    obtain ⟨m,h⟩ := List.mem_filter.mp mt
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨m,h.1⟩
  suffices h : ∃ rs : List Record, (do return (← (tablesFor f s).mapM (rowsIn b f)).flatten : Option _) = some rs ∧
      ∃ qs : List TlsLower.Row, qs.map TlsLower.Row.record = rs ∧ TlsLower.Handled none ⟨b,f,s⟩ good qs ∧ ∀ q ∈ qs, TlsLower.Safe ⟨b,f,s⟩ q.record by
    obtain ⟨rs,at_,qs,rfl,all,safe⟩ := h
    refine ⟨_,at_,TlsLower.handled_alike ⟨fun _ _ => rfl,rfl⟩ id all (by simp [Function.comp_def]) fun _ _ => ⟨rfl,rfl,rfl,id⟩,fun r mr => ?_⟩
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mr
    exact safe q mq
  generalize tablesFor f s = l at formed sub
  induction l with
  | nil => exact ⟨[],rfl,[],rfl,.nil,fun _ no => nomatch no⟩
  | cons t l ih =>
    obtain ⟨kind,stride,all⟩ := formed t List.mem_cons_self
    obtain ⟨mt,info⟩ := sub t List.mem_cons_self
    obtain ⟨rs,rest,qs,eq',more,rest_safe⟩ := ih (fun u m => formed u (List.mem_cons_of_mem _ m)) fun u m => sub u (List.mem_cons_of_mem _ m)
    have fits := (read_shape old).2 t mt (fun zero => by rw [read_null old mt zero] at kind; cases kind) (by rw [kind]; decide)
    have one := TlsLower.lower_undone ran mt kind stride fits (by rw [info]; exact at_mem old ms) loaded fun i lt => by
      obtain ⟨good_,fine⟩ := all i lt
      exact ⟨good_,fine.code,fine.inside,by simpa only [marks] using fine.thread⟩
    simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rest
    obtain ⟨xs,at_,rfl⟩ := rest
    exact ⟨_,by simp [rowsIn,kind,stride,at_]; rfl,TlsLower.rowsAt b t ++ qs,by simp [TlsLower.rowsAt,eq',Function.comp_def],TlsLower.handled_append one.1 more,fun q mq => (List.mem_append.mp mq).elim (one.2 q) (rest_safe q)⟩

/-- **If the reference reads the relocations of the prepared file, those of the file itself are ordinary or belong to thread-local accesses
that get shorter.** Without `--wrap`. -/
theorem prepared_served {o : LinkFinish.Options} (plain : o.wrap.isEmpty = true) {old new : ByteArray} (steps_ : Equivalence.Prepared o old new) {f g : FileInfo}
    (first : readInfoAs 8 1 old = .ok f) (last : readInfoAs 8 1 new = .ok g) {good : Nat → Prop}
    (formed : ∀ t ∈ g.sections.toList, Counts new g t → Formed good new g t) : ∀ s ∈ f.sections.toList, Counts old f s → Served good old f s := by
  have edited {path : String} {hide : Bool} {s t : LinkFinish.Inputs} {c : Option ByteArray} (ran : (o.object path hide old).run s = .ok (c,t)) {h : FileInfo}
      (read : readInfoAs 8 1 (c.getD old) = .ok h) (served : ∀ s ∈ h.sections.toList, Counts (c.getD old) h s → Served good (c.getD old) h s) :
      ∀ s ∈ f.sections.toList, Counts old f s → Served good old f s := by
    rcases object_step plain ran first read with same | ⟨_,_,step⟩
    · rw [same] at read served
      obtain rfl := Except.ok.inj (first.symm.trans read)
      exact served
    · exact step.all first read served
  have relaxed {c : ByteArray} {h : FileInfo} {x y : ByteArray × FileInfo} (read : readInfoAs 8 1 c = .ok h) (ran : StaticRelocations.expand c h = .ok x)
      (lower : TlsLower.lower x.1 x.2 = .ok y) (formed : ∀ t ∈ y.2.sections.toList, Counts y.1 y.2 t → Formed good y.1 y.2 t) :
      ∀ s ∈ h.sections.toList, Counts c h s → Served good c h s := by
    obtain ⟨next,_⟩ := expand_moved (wrap := []) (old := c) (f := h) read ran
    have back := (lower_back next lower formed).2
    rcases expand_step read ran with rfl | ⟨_,_,step⟩
    · exact back
    · exact step.all read next back
  cases steps_ with
  | edited ran => exact edited ran last fun s ms c => formed_served (formed s ms c)
  | @relaxed _ _ _ _ _ h x y ran read expand lower =>
    have := (lower_moved (wrap := []) (old := x.1) (f := x.2) (expand_moved (wrap := []) (old := old) (f := f) read expand).1 lower).1
    obtain rfl := Except.ok.inj (this.symm.trans last)
    exact edited ran read (relaxed read expand lower formed)
  | @renamed _ _ _ _ _ h x y _ _ ran read expand lower rename_ =>
    have := (lower_moved (wrap := []) (old := x.1) (f := x.2) (expand_moved (wrap := []) (old := old) (f := f) read expand).1 lower).1
    exact edited ran read (relaxed read expand lower (rewrite_back this rename_ last formed))

#print axioms prepared_served
end LinkReference.Edited

namespace LinkReference.TlsLower
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

private theorem plain_code {code k} (ok : kindOf code = .ok k) : code ∉ 18 :: 23 :: 19 :: 20 :: alone := by
  unfold kindOf at ok
  split at ok <;> first | decide | (simp [throw,throwThe,MonadExceptOf.throw] at ok)

private theorem row_fine {idx b f s id p r} (ok : readRow .reference idx b f s id p = .ok r) : Fine ⟨b,f,s⟩ (StaticRelocations.row b p) := by
  unfold readRow at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨kind,known,ok⟩ := bind_read ok
  obtain ⟨_,fits,_⟩ := bind_read ok
  have fits : number b p 8 + kind.form.width ≤ s.size := by simpa using checked fits
  have code := plain_code known
  simp only [List.mem_cons,not_or] at code
  exact ⟨by simpa only [StaticRelocations.row,List.mem_cons,not_or] using code.2.2,Nat.le_trans (Nat.le_add_right _ _) fits,
    fun c => c.elim (fun c => absurd c code.2.1) fun c => absurd c code.1⟩

/-- What the reader checks of a row that it does not skip. -/
theorem reader_fine {mode idx b f s id r} (known : mode = .reference ∨ mode = .runtime) (full : s.kind ≠ 8)
    (ok : sitesOf mode idx b f s id = .ok r) : ∀ p ∈ activeRows b s (rowOffsets f s), Fine ⟨b,f,s⟩ (StaticRelocations.row b p) := by
  unfold sitesOf readSites at ok
  split at ok
  · rename_i zero; exact absurd (by simpa using zero) full
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨rows,read,_⟩ := bind_read rest
  intro p mp
  rcases known with rfl | rfl
  · obtain ⟨_,_,row⟩ := read_all read p mp
    exact row_fine row
  · obtain ⟨_,_,row⟩ := read_all read p mp
    dsimp only at row
    unfold runtimeRow at row
    dsimp only at row
    split at row
    case h_2 => cases row
    rename_i sym found
    obtain ⟨_,_,row⟩ := bind_read row
    split at row
    · obtain ⟨_,_,row⟩ := bind_read row
      exact row_fine row
    · rename_i tls
      obtain ⟨_,thread,row⟩ := bind_read row
      obtain ⟨_,_,row⟩ := bind_read row
      obtain ⟨_,fits,_⟩ := bind_read row
      have fits := checked fits
      simp only [decide_eq_true_eq] at fits
      have code : number b (p+8) 4 = 23 ∨ number b (p+8) 4 = 18 := by
        simp only [Bool.and_eq_true,bne_iff_ne] at tls; omega
      refine ⟨by simp only [StaticRelocations.row]; rcases code with c | c <;> rw [c] <;> decide,Nat.le_trans (Nat.le_add_right _ _) fits,fun _ => ?_⟩
      simp only [StaticRelocations.row,found,Option.any_some]
      exact checked thread

#print axioms reader_fine
end LinkReference.TlsLower
