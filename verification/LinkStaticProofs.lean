import LinkStaticImage

/-! What a fixed executable with a C library's startup files means: its
stubs dispatch through the resolvers, its TLS fields are thread-pointer
offsets, and its unwind table is one unbroken sequence of records. -/
namespace LinkObjects.Cfi

/-- Adjacent records from an offset to the end of the table. The zero
word that ends the table can only be the last record. -/
inductive Tiles (size : Nat) : Nat → List Entry → Prop
  | done : Tiles size size []
  | step {off e es} : e.start = off → 4 ≤ e.size → (e.kind = .stop → e.finish = size) →
      Tiles size e.finish es → Tiles size off (e :: es)

private theorem readEntry_spec {b : ByteArray} {base size off : Nat} {cies : List Nat} {e : Entry}
    (ok : readEntry b base size cies off = some e) :
    e.start = off ∧ 4 ≤ e.size ∧ (e.kind = .stop → e.finish = size) := by
  unfold readEntry at ok
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  · obtain ⟨_,last,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at last
    · rename_i h
      cases ok
      exact ⟨rfl,Nat.le_refl _,fun _ => by simpa [Entry.finish] using h⟩
    · simp [failure] at last
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok
    exact ⟨rfl,Nat.le_add_right ..,by simp⟩
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨rfl,Nat.le_add_right ..,by simp⟩

private theorem entriesFrom_tiles {b : ByteArray} {base size : Nat} (fuel : Nat) {cies : List Nat}
    {off : Nat} {es : List Entry} (ok : entriesFrom b base size fuel cies off = some es) :
    Tiles size off es := by
  induction fuel generalizing cies off es with
  | zero => simp [entriesFrom] at ok
  | succ fuel ih =>
    unfold entriesFrom at ok
    split at ok
    · rename_i h
      cases ok
      rw [beq_iff_eq.mp h]
      exact .done
    · obtain ⟨e,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest,next,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      obtain ⟨start,min,last⟩ := readEntry_spec read
      exact .step start min last (ih next)

theorem entries_tile {b : ByteArray} {base size : Nat} {es : List Entry}
    (ok : entries b base size = some es) : base+size ≤ b.size ∧ Tiles size 0 es := by
  unfold entries at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.2,entriesFrom_tiles _ ok⟩
  · contradiction

end LinkObjects.Cfi

namespace LinkReference.Static
open LinkObjects LinkPlan LinkResolve LinkLayout Relr.Elf

variable {s : Input} {x : Image} {b : ByteArray}

theorem link_checked (ok : link s = .ok b) :
    ∃ x, prepare s = .ok x ∧ x.plan.ValidFile b ∧ x.Verified b := by
  obtain ⟨x,ready,rest⟩ := bind_read ok
  split at rest
  · rename_i out encoded
    obtain ⟨_,cert,rest⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at rest
    subst out
    exact ⟨x,ready,Pic.write_correct encoded,of_decide_eq_true (checked cert)⟩
  · contradiction

theorem link_correct (ok : link s = .ok b) : check s b = true := by
  obtain ⟨x,ready,valid,cert⟩ := link_checked ok
  simp only [check,ready,Bool.and_eq_true]
  exact ⟨(Pic.check_iff ..).mpr valid,decide_eq_true cert⟩

/-- Every unwind section that reaches the image is a whole table. -/
theorem unwind_table (cert : x.Verified b) {o : Packing.OutputSection} (mem : o ∈ x.placed.outputs)
    (frame : o.placed.group.first.block.unwind = true) :
    ∃ es, Cfi.entries b o.file (o.placed.stop-o.placed.addr) = some es ∧
      Cfi.Tiles (o.placed.stop-o.placed.addr) 0 es := by
  have h := List.all_eq_true.mp cert.1 o (List.mem_filter.mpr ⟨mem,frame⟩)
  obtain ⟨es,read⟩ := Option.isSome_iff_exists.mp h
  exact ⟨es,read,(Cfi.entries_tile read).2⟩

/-! ## IFUNC dispatch -/

/-- The slot and resolver named by each record, in table order. -/
def Table.actions (t : Table) : List (Nat × Nat) :=
  t.targets.zipIdx.map fun (r,k) => (t.slots+8*k,r.resolver)

/-- Startup calls each resolver and stores the result in its slot. -/
def applyAll (run : Nat → Nat) (rows : List (Nat × Nat)) (mem : Nat → Nat) : Nat → Nat :=
  rows.foldl (fun mem row p => if p = row.1 then run row.2 else mem p) mem

private theorem untouched {run : Nat → Nat} {rows : List (Nat × Nat)} {mem : Nat → Nat} {p : Nat}
    (other : ∀ row ∈ rows, row.1 ≠ p) : applyAll run rows mem p = mem p := by
  unfold applyAll
  induction rows generalizing mem with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp other
    rw [List.foldl_cons,ih rest,ite_eq_right (fun h => first h.symm)]

private theorem stored {run : Nat → Nat} {rows : List (Nat × Nat)} (distinct : (rows.map Prod.fst).Nodup)
    {mem : Nat → Nat} {row : Nat × Nat} (named : row ∈ rows) :
    applyAll run rows mem row.1 = run row.2 := by
  induction rows generalizing mem with
  | nil => contradiction
  | cons r rows ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    change applyAll run rows _ _ = _
    rcases List.mem_cons.mp named with rfl | tail
    · rw [untouched]
      · simp
      · exact fun q m eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) m)
    · exact ih distinct.2 tail

theorem Table.distinct (t : Table) : (t.actions.map Prod.fst).Nodup := by
  have eq : t.actions.map Prod.fst = (List.range t.targets.length).map (fun k => t.slots+8*k) := by
    simp only [actions,List.map_map]
    have h := congrArg (List.map fun k => t.slots+8*k) (List.zipIdx_map_snd 0 t.targets)
    rw [List.map_map] at h
    simpa [List.range_eq_range',Function.comp_def] using h
  rw [eq]
  exact List.Pairwise.map _ (fun a b (h : a ≠ b) => by omega) List.nodup_range

/-- Follow the k-th function address in the file. The instruction there is
an indirect jump, and after startup its slot holds what the k-th resolver
returned. The k-th mapped record is what asked startup to do so. -/
theorem dispatch (cert : x.Verified b) {t : Table} (has : t ∈ x.table) {k : Nat} {f : Target}
    (at' : t.targets[k]? = some f) (run : Nat → Nat) (mem : Nat → Nat) :
    let ps := segments b
    let slot := t.slots+8*k
    (∀ n < 6, Relr.Mapping.loadedByte ps (bytes b) (f.stub+n) = StaticIfunc.code[n]?) ∧
    (word b 4 ps (f.stub+6)).map (fun d => (f.stub+10+d) % 2^32) = some (slot % 2^32) ∧
    word b 8 ps (t.records+24*k) = some slot ∧
    word b 8 ps (t.records+24*k+8) = some StaticIfunc.irelative ∧
    word b 8 ps (t.records+24*k+16) = some f.resolver ∧
    applyAll run t.actions mem slot = run f.resolver := by
  have row : (f,k) ∈ t.targets.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr at'
  obtain ⟨_,code,jump,target,kind,resolver⟩ := cert.2 t has (f,k) row
  refine ⟨code,jump,target,kind,resolver,?_⟩
  exact stored t.distinct (row := (t.slots+8*k,f.resolver)) (List.mem_map.mpr ⟨(f,k),row,rfl⟩)

/-- Two functions have the same address only if they are the same row. -/
theorem stub_addresses (cert : x.Verified b) {t : Table} (has : t ∈ x.table) {i k : Nat} {f g : Target}
    (first : t.targets[i]? = some f) (second : t.targets[k]? = some g) (same : f.stub = g.stub) : i = k := by
  have a := (cert.2 t has (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr first)).1
  have c := (cert.2 t has (g,k) (List.mk_mem_zipIdx_iff_getElem?.mpr second)).1
  simp only at a c
  omega

/-! ## Thread-local fields -/

/-- A TPOFF field, including one rewritten from an initial-exec load, adds
to the thread pointer to give the variable in the first TLS block. -/
theorem thread_local {image : LinkLayout.Image} (valid : LinkLayout.Valid image) {l : Layout} {find : Resolve}
    {tp : Nat} {a : Site} {d : Defn} (winner : a.key.bind find = some d) (tls : d.kind = 6)
    (address : a.kind.isSize = false)
    (mem : LinkPlan.place l find (Tls.lower find tp a) ∈ image.fields) (actual : Nat) :
    (LinkLayout.loaded image (LinkPlan.place l find (Tls.lower find tp a)) + actual) % modulus =
      ((target l d : Int) + a.addend + actual - tp) % modulus := by
  rw [LinkLayout.loaded_ok valid mem]
  simp [Tls.lower,winner,tls,address,LinkPlan.place,targetFor,signed64,modulus]
  split <;> omega

end LinkReference.Static
