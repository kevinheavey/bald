import UndefinedRefused
import DriverDiagnosticRoomTables

/-! Capacity for GNU live undefined diagnosis. Count the decoded records before
candidate filtering, independently of marks, discard masks and script policy.
Each occurrence of a file or section pays separately, even for shared tables. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose.DriverDiagnosticRoom
open bald_undefined_collect
open bald_input_types (ObjectFile GlobalId)
open bald_elf_abi (Rela)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem splitOk {α β : Type} {m : Result α} {f : α → Result β} {out : β}
    (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · simp at h

/-- A GNU relocation iteration can append at most one live site. -/
private theorem liveBound {inputs : Inputs (σ := σ)} {obj : ObjectFile (σ := σ)}
    {table} {file sec : Std.Usize} {dead : Bool} {it rs} (reads : Yields it rs) :
    ∀ {live dropped live' dropped'}, relocated_references_loop inputs obj it inputs.script
      inputs.ld_lld inputs.need_dead inputs.debug table file sec live dropped dead false false none =
      ok (live',dropped') → live'.val.length ≤ live.val.length + rs.length := by
  induction reads with
  | nil done_ =>
    intro live dropped live' dropped' ran
    rw [relocated_references_loop,LoopRounds.last (y := (live,dropped))
      (by simp [relocated_references_loop.body,done_])] at ran
    cases same ran
    simp
  | @cons it it' r rs next _ ih =>
    intro live dropped live' dropped' ran
    rw [relocated_references_loop,loop.eq_1] at ran
    simp only [relocated_references_loop.body,next,bind_ok] at ran
    obtain ⟨round,body,ran⟩ := splitOk ran
    simp only [Bool.false_eq_true,ite_false] at body
    obtain ⟨o,_,body⟩ := splitOk body
    simp only [List.length_cons]
    cases o with
    | none =>
      rw [← same body] at ran
      have := ih ran
      omega
    | some g =>
      simp only [bind_ok] at body
      cases dead with
      | true =>
        simp only [ite_true] at body
        obtain ⟨d,_,body⟩ := splitOk body
        rw [← same body] at ran
        have := ih ran
        omega
      | false =>
        simp only [in_dead_record,Bool.false_eq_true,ite_false] at body
        obtain ⟨d,no,body⟩ := splitOk body
        cases same no
        simp only [Bool.false_eq_true,ite_false] at body
        obtain ⟨v,push,body⟩ := splitOk body
        rw [← same body] at ran
        have := ih ran
        have := pushed push
        omega

/-- Interface to the foreign relas_for and iterator operations. A failed
lookup contributes no sites and requires no iterator witness. -/
def Decoded (obj : ObjectFile (σ := σ)) (rows : Nat → List Rela) : Prop :=
  ∀ (sec : Std.Usize), sec.val < obj.sections.val.length → ∀ table,
    ObjectFile.relas_for obj sec = ok (.Ok table) → Reads obj sec (rows sec.val)

private theorem sectionBound {inputs : Inputs (σ := σ)} {has noload} {file sec : Std.Usize}
    {obj : ObjectFile (σ := σ)} {rows} (gnu : inputs.ld_lld = false)
    (decoded : Decoded obj rows) (inside : sec.val < obj.sections.val.length) {a b : Uses}
    (ran : section_references inputs (has,noload) (file,obj) sec a = ok b) :
    b.1.val.length ≤ a.1.val.length + (rows sec.val).length := by
  have rest : ∀ {discarded}, (do
      let r ← ObjectFile.relas_for obj sec
      match r with
      | .Ok table => relocated_references inputs (file,obj) (sec,discarded,has) table a
      | .Err _ => ok a) = ok b → b.1.val.length ≤ a.1.val.length + (rows sec.val).length := by
    intro discarded run
    obtain ⟨r,read,run⟩ := splitOk run
    cases r with
    | Err e => cases same run; simp
    | Ok table =>
      obtain ⟨t,it,lookup,start,yields⟩ := decoded sec inside table read
      cases same (read.symm.trans lookup)
      obtain ⟨live,dropped⟩ := a
      obtain ⟨live',dropped'⟩ := b
      simp only [relocated_references,gnu,Bool.false_eq_true,ite_false,bind_ok] at run
      obtain ⟨dead,_,run⟩ := splitOk run
      obtain ⟨i,starts,run⟩ := splitOk run
      cases same (starts.symm.trans start)
      apply liveBound (inputs := inputs) (obj := obj) (table := table) (file := file)
        (sec := sec) (dead := dead) (dropped := dropped) (dropped' := dropped') yields
      rw [gnu]
      exact run
  simp only [section_references] at ran
  obtain ⟨u,_,ran⟩ := splitOk ran
  cases u with
  | true =>
    simp only [ite_true] at ran
    split at ran
    · obtain ⟨d,_,ran⟩ := splitOk ran
      exact rest ran
    · cases same ran; simp
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨d,_,ran⟩ := splitOk ran
    exact rest ran

/-- Records in a consecutive range of sections. -/
def records (rows : Nat → List Rela) (start count : Nat) : List Rela :=
  (List.range' start count).flatMap rows

private theorem rangeBound {inputs : Inputs (σ := σ)} {has noload} {file : Std.Usize}
    {obj : ObjectFile (σ := σ)} {rows} (gnu : inputs.ld_lld = false) (decoded : Decoded obj rows)
    (n : Nat) : ∀ {a b : Std.Usize} {v w : Uses}, b.val ≤ obj.sections.val.length →
    b.val - a.val = n →
    file_references_loop inputs obj ⟨a,b⟩ inputs.script inputs.ld_lld inputs.need_dead
      inputs.debug has noload file v = ok w →
    w.1.val.length ≤ v.1.val.length + (records rows a.val n).length := by
  induction n with
  | zero =>
    intro a b v w _ left ran
    have done_ := LoopRounds.noNumber a b (by omega)
    obtain ⟨v1,v2⟩ := v
    rw [file_references_loop,LoopRounds.last (y := (v1,v2))
      (by simp [file_references_loop.body,done_])] at ran
    cases same ran
    simp
  | succ n ih =>
    intro a b v w high left ran
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [file_references_loop,loop.eq_1] at ran
    simp only [file_references_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := splitOk ran
    obtain ⟨u,one,body⟩ := splitOk body
    rw [← same body] at ran
    have step := sectionBound gnu decoded (by omega) one
    have more := ih high (by omega) ran
    rw [val] at more
    simp only [records,List.range'_succ,List.flatMap_cons,List.length_append] at more ⊢
    omega

theorem fileBound {inputs : Inputs (σ := σ)} {has noload} {file : Std.Usize}
    {obj : ObjectFile (σ := σ)} {rows} (gnu : inputs.ld_lld = false) (decoded : Decoded obj rows)
    {out : Uses} (ran : file_references inputs (has,noload) file obj = ok out) :
    out.1.val.length ≤ (records rows 0 obj.sections.val.length).length := by
  unfold file_references at ran
  obtain ⟨search,_,ran⟩ := splitOk ran
  cases search with
  | false => cases same ran; simp
  | true =>
    simp only [ite_true] at ran
    have h := rangeBound gnu decoded obj.sections.val.length (by simp) rfl ran
    simpa using h

/-- Total records in the file, including non-allocated and discarded sections. -/
def fileCount (rows : ObjectFile (σ := σ) → Nat → List Rela) (obj : ObjectFile (σ := σ)) :=
  (records (rows obj) 0 obj.sections.val.length).length

private theorem joinBound {α : Type} (count : α → Nat) (n : Nat)
    (objects : List α) (outputs : List Uses) (size : outputs.length = objects.length)
    (atIndex : ∀ (k : Nat) obj, objects[k]? = some obj →
      ∃ out, outputs[k]? = some out ∧ out.1.val.length ≤ count obj) :
    (joined n outputs).length ≤ (objects.map count).sum := by
  induction objects generalizing n outputs with
  | nil => simp at size; simp [size,joined]
  | cons obj objects ih =>
    cases outputs with
    | nil => simp at size
    | cons out outputs =>
      obtain ⟨first,here,head⟩ := atIndex 0 obj rfl
      obtain rfl : out = first := Option.some.inj here
      have rest := ih (n+1) outputs (by simpa using size) (fun k x h => atIndex (k+1) x h)
      simp only [joined,placed,List.length_append,List.length_map,List.map_cons,List.sum_cons]
      exact Nat.add_le_add head rest

/-- Count all sites across the actual ordered per-file results of collect.
This also allows budgets other than a uniform per-file limit. -/
theorem readBound {inputs : Inputs (σ := σ)} {has noload files}
    {rows : ObjectFile (σ := σ) → Nat → List Rela} (gnu : inputs.ld_lld = false)
    (decoded : ∀ obj ∈ inputs.files.val, Decoded obj (rows obj))
    (read : Read inputs has noload files) :
    (joined 0 files.val).length ≤ (inputs.files.val.map (fileCount rows)).sum := by
  apply joinBound _ _ _ _ read.1
  intro k obj h
  obtain ⟨out,here,ran⟩ := read.2 k obj h
  exact ⟨out,here,fileBound gnu (decoded obj (List.mem_of_getElem? h)) ran⟩

/-- The bound is independent of the candidate vector and of whether dead
references are needed. In particular it covers every read required by Room. -/
theorem room {inputs : UndefinedDiagnosticInputs (σ := σ)}
    {rows : ObjectFile (σ := σ) → Nat → List Rela} (gnu : inputs.ld_lld = false)
    (decoded : ∀ obj ∈ inputs.files.val, Decoded obj (rows obj))
    (budget : (inputs.files.val.map (fileCount rows)).sum ≤ Std.Usize.max)
    (globals fileGlobals) : Room globals fileGlobals inputs := by
  intro marks needDead has noload files read
  exact Nat.le_trans (readBound (inputs := seen globals fileGlobals inputs marks needDead)
    (rows := rows) gnu decoded read) budget

/-- Executable rank/count check on the actual resolution tables. -/
def checkedPrefix (res : bald_resolve_types.Resolution (σ := σ)) : Bool :=
  prefixCheck (res.globals.val.map fun g => g.rank.val)
    (res.undefined.val.map fun i => (show Std.U32 from i).val) res.undefined_tail.val

omit [Calls σ] in
theorem listed {res : bald_resolve_types.Resolution (σ := σ)} (check : checkedPrefix res = true)
    {id : GlobalId} {g} (is : res.globals.val[(show Std.U32 from id).val]? = some g)
    (rank : g.rank = 0#u8) :
    id ∈ res.undefined.val ∨ res.undefined_tail.val ≤ (show Std.U32 from id).val := by
  unfold checkedPrefix at check
  have zero : (res.globals.val.map fun x => x.rank.val)[(show Std.U32 from id).val]? = some 0 := by
    rw [List.getElem?_map,is,Option.map_some,rank]
    rfl
  rcases covered check zero with mem | past
  · obtain ⟨i,here,e⟩ := List.mem_map.mp mem
    have eq : i = id := UScalar.eq_of_val_eq e
    exact .inl (eq ▸ here)
  · exact .inr past

/-- Serial GNU diagnosis on a 64-bit host. Per-file counts and rank tables
replace both the abstract Room premise and the per-symbol traversal premise.
The successful outer Aeneas run can still return a Rust error. -/
theorem serialRefused {diagnostics} {res : bald_resolve_types.Resolution (σ := σ)}
    {inputs : UndefinedDiagnosticInputs (σ := σ)} {result after back}
    (gnu : inputs.ld_lld = false) (final : inputs.relocatable = false)
    (ran : diagnose_live_undefined .alone diagnostics res inputs = ok (result,after,back))
    (host : Std.Usize.max = 2^64 - 1) (few : res.globals.val.length < 2^32)
    (fewFiles : inputs.files.val.length ≤ 2^32)
    {rows : ObjectFile (σ := σ) → Nat → List Rela}
    (decoded : ∀ obj ∈ inputs.files.val, Decoded obj (rows obj))
    (small : ∀ obj ∈ inputs.files.val, fileCount rows obj < 2^32)
    (check : checkedPrefix res = true)
    {id : GlobalId} {g} (is : res.globals.val[(show Std.U32 from id).val]? = some g)
    (rank : g.rank = 0#u8) (undefined : g.def = .WeakUndef) (needed : g.strong ≠ 0#u32)
    (refuses : Refuses inputs.undef_action inputs.unresolved inputs.ignore_unresolved g g.visibility)
    (used : Used res.globals.deref res.file_globals.deref inputs id) : ∃ e, result = .Err e := by
  have budget := totalBound fewFiles small
  rw [← host] at budget
  exact undefined_refused gnu final ran (room (rows := rows) gnu decoded budget _ _) few fewFiles
    is (listed check is rank) rank undefined needed refuses used

#print axioms fileBound
#print axioms readBound
#print axioms room
#print axioms listed
#print axioms serialRefused
end bald_undefined_diagnose.DriverDiagnosticRoom
