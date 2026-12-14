import RelrParsedDual
import RelrRustHistory

/-!
A normalized mixed edit history with an actual ByteArray between edits.
Each invocation reads the program headers, reconstructs the directory
and locates both tables anew. Only the field list is external. No
parsed image, dynamic slot or layout survives to the next edit.
-/
namespace Relr.Elf.Restart

open Metadata Mapping History Refinement FileHistory MappedHistory Store

def material (n : Nat) (f : File) : ByteArray := ⟨Array.ofFn (fun i : Fin n => UInt8.ofNat (f i))⟩

@[simp] theorem material_size (n : Nat) (f : File) : (material n f).size = n :=
  Array.size_ofFn _

def FiniteFile (n : Nat) (f : File) : Prop :=
  ∀ i, f i < 256 ∧ (n ≤ i → f i = 0)

theorem finite_bytes (b : ByteArray) : FiniteFile b.size (bytes b) := by
  intro i
  unfold bytes
  split
  · rename_i h
    exact ⟨(b.get ⟨i,h⟩).val.isLt,by intro; omega⟩
  · exact ⟨by decide,fun _ => rfl⟩

theorem restore {n : Nat} {f : File} (ok : FiniteFile n f) :
    bytes (material n f) = f := by
  funext i
  unfold bytes
  split
  · rename_i h
    change (Array.ofFn (fun j : Fin n => UInt8.ofNat (f j)))[i].toNat = f i
    rw [Array.getElem_ofFn]
    exact Nat.mod_eq_of_lt (ok i).1
  · rename_i h
    rw [material_size] at h
    exact ((ok i).2 (by omega)).symm

theorem queue_finite {l : Layout} {ws : List Write} {f : File}
    (finite : FiniteFile l.size f) (bound : InBounds l ws) :
    FiniteFile l.size (queue f ws) := by
  induction ws generalizing f with
  | nil => exact finite
  | cons a ws ih =>
    obtain ⟨⟨fit,valid⟩,tail⟩ := List.forall_mem_cons.mp bound
    apply ih _ tail
    intro i
    by_cases inside : a.offset ≤ i ∧ i < a.offset + a.bytes.length
    · rw [changed f a i inside]
      exact ⟨valid _ (List.getElem_mem _ _ _), by intro; omega⟩
    · rw [unchanged f a i (by omega)]
      exact finite i

/-- The writable ranges are disjoint from the ELF64 header and the
program header array. No section metadata needs to be preserved. -/
def Keeps (b : ByteArray) (ws : List Write) : Prop :=
  ∀ a ∈ ws, 64 ≤ a.offset ∧
    Apart a.offset a.bytes.length (start b 8) (count b 8 * 56)

theorem header_frame {b : ByteArray} {ws : List Write} (kept : Keeps b ws) (p n : Nat)
    (inside : p + n ≤ 64 ∨ (start b 8 ≤ p ∧ p+n ≤ start b 8 + count b 8 * 56)) :
    read (queue (bytes b) ws) p n = read (bytes b) p n := by
  apply read_frame
  intro a ha
  obtain ⟨front,off⟩ := kept a ha
  unfold Apart at off
  omega

private theorem header_eq {b c : ByteArray} (x : Nat)
    (eq : ∀ p n, x ≤ p → p+n ≤ x+56 → number c p n = number b p n) :
    header c 8 x = header b 8 x := by
  unfold header
  dsimp only
  rw [eq x 4 (by omega) (by omega), eq (x+8) 8 (by omega) (by omega),
    eq (x+8+8) 8 (by omega) (by omega), eq (x+8+3*8) 8 (by omega) (by omega),
    eq (x+8+3*8+8) 8 (by omega) (by omega)]

theorem headers_eq {b c : ByteArray} {ws : List Write} (kept : Keeps b ws)
    (written : bytes c = queue (bytes b) ws) :
    start c 8 = start b 8 ∧ count c 8 = count b 8 ∧ headers c 8 = headers b 8 := by
  have same (p n : Nat)
      (inside : p+n ≤ 64 ∨ (start b 8 ≤ p ∧ p+n ≤ start b 8 + count b 8 * 56)) :
      number c p n = number b p n := by
    rw [number, written, header_frame kept p n inside]
    rfl
  have hs : start c 8 = start b 8 := same 32 8 (.inl (by decide))
  have hn : count c 8 = count b 8 := same 56 2 (.inl (by decide))
  refine ⟨hs,hn,?_⟩
  rw [headers,headers,hs,hn]
  apply List.map_congr_left
  intro i hi
  have mem := List.mem_range.mp hi
  change header c 8 (start b 8 + i * 56) = header b 8 (start b 8 + i * 56)
  exact header_eq _ (fun p n lo hi => same p n (.inr (by omega)))

def virtualSlot (dyn : Segment) (o : Nat) := dyn.vaddr + (o - dyn.offset)

def boot (b : ByteArray) (slots : List Nat) : Option (Dual.Layouts × Dual.Snapshot) := do
  let ss := headers b 8
  let [dyn] := ss.filter (fun s => s.kind == 2) | none
  let z : Directory.Region := ⟨dyn.offset,dyn.filesz⟩
  let s ← Dual.cold z ss b.size slots (bytes b)
  let m : Map := ⟨ss,b.size,virtualSlot dyn s.left.addrTag,virtualSlot dyn s.left.sizeTag,slots⟩
  return (⟨m,virtualSlot dyn s.right.addrTag,virtualSlot dyn s.right.sizeTag,z⟩,s)


variable {b c : ByteArray} {e : Parsed} {ts : Tags} {d : Dual.Layouts} {p : Dual.Plan}

structure Source (b : ByteArray) (e : Parsed) (d : Dual.Layouts) : Prop where
  size : d.relr.size = b.size
  headers : d.relr.segments = Metadata.headers b 8
  dynamic : d.relr.segments.filter (fun s => s.kind == 2) = [e.dynamic]
  reg : d.region = region e
  ok : layoutOk d.relr.segments d.relr.size
  mapped : mapRange d.relr.segments d.relr.size e.dynamic.vaddr e.dynamic.filesz = some e.dynamic.offset
  small : d.relr.size < 2^64

theorem source (s : Sound b e ts) (w : e.width = 8) (size : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = region e) :
    Source b e d := by
  refine ⟨size,?_,?_,reg,?_,?_,?_⟩
  · rw [seg, s.exactHeaders, w]
  · rw [seg]; exact s.dynamic
  · rw [seg,size]; exact s.ok
  · rw [seg,size]; exact s.mapped
  · rw [size]; exact s.small

private theorem recover (s : Source b e d) {f : File} {k a : Nat}
    (hit : d.region.locate f k = some (offset d.relr a))
    (has : (mapRange d.relr.segments d.relr.size a 8).isSome) :
    virtualSlot e.dynamic (offset d.relr a) = a := by
  rw [s.reg] at hit
  obtain ⟨i,hi,eq⟩ := Dual.position hit
  change i < e.dynamic.filesz / 16 at hi
  change offset d.relr a = e.dynamic.offset + 16*i + 8 at eq
  have mapped := mapRange_subrange s.ok s.mapped (16*i+8) 8 (by omega) (by omega)
  obtain ⟨o,orig⟩ := Option.isSome_iff_exists.mp has
  have dest := (mapRange_sound orig).1
  have same : offset d.relr a = o := by simp [offset,dest]
  rw [show e.dynamic.offset + (16*i+8) = o by omega] at mapped
  have virtual := offsetOf_injective s.ok (mapRange_sound mapped).1 dest
  unfold virtualSlot
  omega

def snapshot (d : Dual.Layouts) (p : Dual.Plan) : Dual.Snapshot :=
  ⟨d.left,d.right,Decisions.render 8 false p.relr,p.rela⟩

private theorem restoreMap (s : Source b e d) (static : Dual.Static d)
    (r : Dual.Ready d p (bytes b)) :
    Dual.Layouts.mk ⟨d.relr.segments,d.relr.size,virtualSlot e.dynamic d.left.addrTag,
      virtualSlot e.dynamic d.left.sizeTag,d.relr.fields⟩
      (virtualSlot e.dynamic d.right.addrTag) (virtualSlot e.dynamic d.right.sizeTag) d.region = d := by
  have l := static.left
  have t := static.right
  simp only [check,Bool.and_eq_true] at l t
  have a : virtualSlot e.dynamic d.left.addrTag = d.relr.addrTag :=
    recover s r.tags.left.1 l.1.1.1.1.2
  have n : virtualSlot e.dynamic d.left.sizeTag = d.relr.sizeTag :=
    recover s r.tags.left.2 l.1.1.1.2
  have x : virtualSlot e.dynamic d.right.addrTag = d.relaAddr :=
    recover s r.tags.addr t.1.1.1.1.2
  have y : virtualSlot e.dynamic d.right.sizeTag = d.relaSize :=
    recover s r.tags.size t.1.1.1.2
  rw [a,n,x,y]

theorem boot_exact (s : Source b e d) (static : Dual.Static d)
    (r : Dual.Ready d p (bytes b)) :
    boot b d.relr.fields = some (d,snapshot d p) := by
  have data : Dual.cold (region e) d.relr.segments d.relr.size d.relr.fields (bytes b)
      = some (snapshot d p) := by
    rw [← s.reg]
    exact Dual.scan_exact r
  have same := restoreMap s static r
  rw [s.reg] at same
  unfold boot
  simp only [← s.headers, s.dynamic, ← s.size]
  change (Dual.cold (region e) d.relr.segments d.relr.size d.relr.fields (bytes b)).bind _ = _
  rw [data]
  exact congrArg (fun x => some (x,snapshot d p)) same


open RustEdit

/-- The interpreter has no checkpoint input. It discards the recovered
layout after each edit and uses only the newly materialized ByteArray. -/
def restart (style : Style) (slots : List Nat) (choose : Scheduler) :
    Nat → ByteArray → List Dual.Edit → Option (ByteArray × List Dual.Report)
  | _, b, [] => some (b,[])
  | i, b, x :: xs => do
    let (d,s) ← boot b slots
    let (ws,result) ← prepare style d (bytes b) x s
    let (g,ok) := dispatch s.left (bytes b) (choose i ws)
    if !ok then none else
      let (last,reports) ← restart style slots choose (i+1) (material b.size g) xs
      return (last,result :: reports)

def countValid (style : Style) (idx : Option Nat) (d : Dual.Layouts) (f : File) (p : Dual.Plan) :=
  match style with
  | .normalized => True
  | .rebuild => Dual.Rebuild.Counter d f idx p.rela

def changes (style : Style) (idx : Option Nat) (d : Dual.Layouts) (p : Dual.Plan) (x : Dual.Edit) :=
  match style with
  | .normalized => Dual.expected d p x
  | .rebuild => Dual.Rebuild.records d idx p x

def log (style : Style) (idx : Option Nat) (d : Dual.Layouts) (p : Dual.Plan) (xs : List Dual.Edit) :=
  match style with
  | .normalized => Dual.history d p xs
  | .rebuild => Dual.Rebuild.log d idx p xs

variable {style : Style} {idx : Option Nat}

private theorem step (s : Source b e d) (static : Dual.Static d)
    (r : Dual.Ready d p (bytes b)) (counter : countValid style idx d (bytes b) p)
    (x : Dual.Edit) (allowed : Dual.Allowed d x ∧ Feasible d x) :
    let ws := changes style idx d p x
    let q := (Dual.predict d p x).1
    let g := queue (bytes b) ws
    prepare style d (bytes b) x (snapshot d p) = some (ws,(Dual.predict d p x).2) ∧
    InBounds d.left ws ∧ Dual.Ready d q g ∧ countValid style idx d g q := by
  have done := prepare_exact style static r s.small x allowed.2
  cases style with
  | normalized =>
    obtain ⟨fit,next,_⟩ := Dual.transition static allowed.1 r
    exact ⟨done.trans (congrArg some (Dual.prepare_exact r.valid x)),fit,next,trivial⟩
  | rebuild =>
    exact ⟨done.trans (congrArg some (Dual.Rebuild.stage_exact r counter x)),
      Dual.Rebuild.advances static allowed.1 r counter⟩

theorem Source.updated (s : Source b e d) {ws : List Write} (kept : Keeps b ws)
    (same : c.size = b.size) (written : bytes c = queue (bytes b) ws) :
    Source c e d ∧ (∀ tail, Keeps b tail → Keeps c tail) := by
  obtain ⟨hs,hn,eq⟩ := headers_eq kept written
  exact ⟨⟨s.size.trans same.symm,s.headers.trans eq.symm,s.dynamic,s.reg,s.ok,s.mapped,s.small⟩,
    fun tail h => by simpa only [Keeps,hs,hn] using h⟩

private theorem append (style : Style) (idx : Option Nat) (d : Dual.Layouts) (p : Dual.Plan)
    (x : Dual.Edit) (xs : List Dual.Edit) :
    log style idx d p (x::xs) = changes style idx d p x ++ log style idx d (Dual.predict d p x).1 xs :=
  by cases style <;> rfl

def Outcome (style : Style) (idx : Option Nat) (d : Dual.Layouts) (p : Dual.Plan)
    (b : ByteArray) (xs : List Dual.Edit) (i : Nat) :=
  let result := Dual.forecast d p xs
  let writes := log style idx d p xs
  ∃ final : ByteArray, final.size = b.size ∧
    bytes final = queue (bytes b) writes ∧
    boot final d.relr.fields = some (d,snapshot d result.1) ∧
    Dual.Result d result.1 (bytes final) ∧ countValid style idx d (bytes final) result.1 ∧
    ∀ choose, restart style d.relr.fields choose i b xs = some (final,result.2)

theorem run (s : Source b e d) (static : Dual.Static d) (r : Dual.Ready d p (bytes b))
    (counter : countValid style idx d (bytes b) p)
    (xs : List Dual.Edit) (allowed : ∀ x ∈ xs, Dual.Allowed d x ∧ Feasible d x)
    (kept : Keeps b (log style idx d p xs)) (i : Nat) : Outcome style idx d p b xs i := by
  induction xs generalizing p b i with
  | nil =>
    refine ⟨b,rfl,?_,boot_exact s static r,Dual.result static r,counter,fun _ => rfl⟩
    cases style <;> rfl
  | cons x xs ih =>
    rw [append,Keeps,List.forall_mem_append] at kept
    rw [List.forall_mem_cons] at allowed
    obtain ⟨built,fit,next,count⟩ := step s static r counter x allowed.1
    let ws := changes style idx d p x
    let g := queue (bytes b) ws
    let later := material b.size g
    have finite : FiniteFile d.left.size (bytes b) := by
      change FiniteFile d.relr.size (bytes b)
      rw [s.size]
      exact finite_bytes b
    have good : FiniteFile b.size g := by
      rw [← s.size]
      exact queue_finite finite fit
    have same : bytes later = g := restore good
    have size : later.size = b.size := material_size _ _
    obtain ⟨src,tail⟩ := s.updated kept.1 size same
    dsimp only [g,ws] at same
    rw [← same] at next count
    obtain ⟨final,sz,raw,snap,out,finalCount,rec⟩ :=
      ih src next count allowed.2 (tail _ kept.2) (i+1)
    refine ⟨final,sz.trans size,?_,snap,out,finalCount,?_⟩
    · rw [raw,same,append,queue_append]
    · intro choose
      let plan := choose i ws
      have bound : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (fit a ha).1
      have done : dispatch d.left (bytes b) plan = (g,true) := by
        rw [dispatch, store_scheduled _ _ _ _ plan.perm plan.sorted _ _ plan.parallel bound,
          commit_ok _ bound]
      rw [restart,boot_exact s static r]
      unfold snapshot at built
      simp only [Option.bind_eq_bind, Option.some_bind,built,snapshot]
      dsimp only [plan,ws] at done
      rw [done]
      simp only [Bool.not_true,Bool.false_eq_true,if_false]
      have rest := rec choose
      rw [rest]
      rfl


def Restarts (d : Dual.Layouts) (p : Dual.Plan) (b : ByteArray) : Prop :=
  boot b d.relr.fields = some (d,snapshot d p) ∧
  ∀ xs : List Dual.Edit, (∀ x ∈ xs, Dual.Allowed d x ∧ Feasible d x) →
    (Keeps b (Dual.history d p xs) → Outcome .normalized none d p b xs 0) ∧
    ∀ idx, Dual.Rebuild.Counter d (bytes b) idx p.rela →
      Keeps b (Dual.Rebuild.log d idx p xs) → Outcome .rebuild idx d p b xs 0

/-- Recover metadata anew on every attempt, including after refusals.
The finite final file is independent of all choices of schedule. -/
theorem history (s : Sound b e ts) (w : e.width = 8)
    (static : Dual.Static d) (ready : Dual.Ready d p (bytes b))
    (size : d.relr.size = b.size) (seg : d.relr.segments = e.segments)
    (reg : d.region = region e) : Restarts d p b := by
  have src := source s w size seg reg
  refine ⟨boot_exact src static ready,?_⟩
  intro xs allowed
  exact ⟨fun kept => run (style := .normalized) (idx := none) src static ready trivial xs allowed kept 0,
    fun idx cnt kept => run (style := .rebuild) (idx := idx) src static ready cnt xs allowed kept 0⟩

end Relr.Elf.Restart
