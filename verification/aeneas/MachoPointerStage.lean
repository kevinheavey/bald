import MachoPointerRows
import MachoLinkBaldStage

/-! The rows that Bald collects for the pointers in the inputs are those that the claim about Mach-O links wants. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open MachoPointerFound MachoPointerSpots MachoPointerRows
open MachoLink.Bald (Selected Order Field Site Requests Pointed orderBy order Stands shares)
open MachoLink (Piece Fixup)
open MachoLink.Meaning (Link Seen Image)
namespace MachoPointerStage
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false

/-- Where a relocation of a section puts its field. -/
abbrev spotOf (start : Std.U64) (p : bald_macho_read.pairs.PairedRelocation) : Nat := start.val+p.reloc.r_address.val.toNat

/-- What reading says of a pointer: its target, its addend, and the kind of section that it is in. -/
structure Read (input : PointerInputs) (x : Selected) (l : Link) (o : Std.Usize) (obj : bald_macho_input.MachoObject)
    (sec : bald_macho_input.MachoSection) (start : Std.U64) (p : bald_macho_read.pairs.PairedRelocation) (file : Nat) (q : MachoLink.Fixup) (stored : Nat) : Prop where
  target : ∃ target, Target input x (shares l) l.job.resolved.follow o obj p.reloc target ∧
    (match q.target with
      | .section_ _ => target = none
      | .symbol i => ∃ r, target = some r ∧ Stands x l file i r) ∧
    (holds_descriptors sec = ok true → ∃ row g, target = some row ∧ row.external = true ∧ x.names row.name = some (.import_ g))
  arch : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM
  addend : ∀ signing a, auth_and_addend obj sec p.reloc = ok (.Ok signing) → bind_addend obj sec p signing = ok (.Ok a) →
    a.val = MachoLink.Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend

/-- How the pointers of the claim stand for relocations of Bald's objects. Reading and layout owe this. -/
structure Same (input : PointerInputs) (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) : Prop where
  fits : x.Fits l
  laid : Laid input
  pie : input.no_pie = false
  /-- Offsets aren't negative, and addresses have 64 bits. -/
  sized : ∀ o k j obj sec start p, Place input o k j obj sec start p → spotOf start p < 2^64 ∧ 0 ≤ p.reloc.r_address.val
  /-- Each pointer that an object asks for is one that Bald finds, among the data. Of equal constants in several objects Bald reads one, which asks for the same. -/
  found : ∀ z file q y stored, Site l s im places z file q y stored → (x.object file).isSome = true → ∃ file' q' y' stored', Site l s im places z file' q' y' stored' ∧
    order l file' stored' q' = order l file stored q ∧ ∃ o k j obj sec start p, Place input o k j obj sec start p ∧ spotOf start p = z ∧
      Inside input.data_segments.val z ∧ Read input x l o obj sec start p file' q' stored'
  /-- Bald takes nothing else in a piece for a pointer. -/
  else_ : ∀ o k j obj sec start p r, Place input o k j obj sec start p → Makes input o obj sec start p (some r) → ∀ i a, im.at i = some a →
    a < spotOf start p+8 → spotOf start p < a+l.pieces.all[i]!.size → ∃ file q y stored, Field l s im i (spotOf start p) file q y stored
  /-- What it takes for one is one. -/
  back : ∀ o k j obj sec start p r, Place input o k j obj sec start p → Makes input o obj sec start p (some r) →
    ∃ file q y stored, Site l s im places (spotOf start p) file q y stored ∧ (x.object file).isSome = true
  /-- No two of them are for the same address. -/
  apart : ∀ o k j obj sec start p r o' k' j' obj' sec' start' p' r', Place input o k j obj sec start p → Makes input o obj sec start p (some r) →
    Place input o' k' j' obj' sec' start' p' → Makes input o' obj' sec' start' p' (some r') → spotOf start p = spotOf start' p' → (o,k,j) = (o',k',j')

/-- The address of a row's field. -/
def placeOf (input : PointerInputs) (seg : bald_macho_ids.OutputSegmentId) (off : Std.U64) : Nat :=
  (spot input.data_segments.val input.text_segment_index.val seg.val off.val).getD 0

def originOf (library : bald_macho_ids.DylibOrdinal) : MachoLink.Origin := match MachoLink.Image.origin library.val with
  | .ok o => o
  | .error _ => .self

/-- Bald's rows as requests to dyld. -/
def requests (input : PointerInputs) (out : DataPointers) : Requests where
  slides := out.rebases.val.map fun r => placeOf input r.seg r.seg_off
  binds := out.direct_binds.val.map fun r =>
    ⟨placeOf input r.bind.seg r.bind.seg_off,textOf r.bind.name,r.bind.addend.val,originOf r.bind.dylib_ordinal,r.bind.weak⟩
  shares := out.weak_binds.val.map fun r => ⟨placeOf input r.seg r.seg_off,textOf r.name,r.addend.val⟩

def entryOf (input : PointerInputs) : Row → Nat × Order
  | .slide r => (placeOf input r.seg r.seg_off,.slide)
  | .bind r => (placeOf input r.bind.seg r.bind.seg_off,.bind (textOf r.bind.name) r.bind.addend.val)
  | .share r => (placeOf input r.seg r.seg_off,.share (textOf r.name) r.addend.val)

theorem entry_is {input : PointerInputs} {z : Nat} {q : Row} (h : At input z q) : entryOf input q = (z,asOrder q) := by
  cases q <;> simp only [entryOf,placeOf,asOrder,show _ = some z from h,Option.getD_some]

theorem requests_table {input : PointerInputs} {out : DataPointers} : (((requests input out).table : List (Nat × Order)) : Multiset (Nat × Order)) = (rows out).map (entryOf input) := by
  simp only [rows,Requests.table,requests,Multiset.map_add,Multiset.map_coe,List.map_map,← Multiset.coe_add]
  rfl

/-- A pointer is for something with an address, or with a name. -/
theorem home_of {l : Link} {s : Seen} {im : Image} {places} {z file : Nat} {q : MachoLink.Fixup} {y stored} (plain : l.job.arch ≠ .arm64e)
    (h : Site l s im places z file q y stored) {k : Nat} (target : q.target = .symbol k) :
    (∃ p, l.job.resolved.home (l.job.resolved.referent file k) = .outside p) ∨ ∃ im base a, l.address im base (l.job.resolved.referent file k) = some a := by
  obtain ⟨_,_,_,run,_⟩ := h.run
  obtain ⟨_,_,_,_,stored,_,asks⟩ := MachoLink.Bald.pointer_is plain run
  generalize y.to = t at asks
  cases asks with
  | section_ e => rw [target] at e; cases e
  | symbol e at_ => rw [target] at e; cases e; exact .inr ⟨_,_,_,at_⟩
  | «name» e why => rw [target] at e; cases e; exact why.imp_right fun ⟨a,at_⟩ => ⟨_,_,a,at_⟩

/-- What the rows of the inputs have to do with the claim. -/
structure Right (input : PointerInputs) (out : DataPointers) (x : Selected) (l : Link) (s : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) : Prop where
  rows : Pointed x l s im places (requests input out).table
  names : ∀ r ∈ out.direct_binds.val, Imported input r

/-- **The rows for pointers are those of the claim.** -/
theorem table_right {par : bald_par.Par} {input : PointerInputs} {out : DataPointers} {x : Selected} {l : Link} {s : Seen} {im : Image}
    (plain : l.job.arch ≠ .arm64e) (reads : Readable input) {places} (same : Same input x l s im places) (run : collect_pointers par input = ok (.Ok out)) :
    Right input out x l s im places := by
  obtain ⟨es,gives⟩ := found reads run
  have own (e) (m : e ∈ es) : ∃ a obj sec start p, spotOf start p = a ∧ Place input e.1.1 e.1.2.1 e.1.2.2 obj sec start p ∧
      Makes input e.1.1 obj sec start p (some e.2) := by
    obtain ⟨_,obj,sec,start,p,rest⟩ := gives.own e m
    exact ⟨_,obj,sec,start,p,rfl,rest⟩
  choose! at_ obj sec start p place_ place makes using own
  have there (e) (m : e ∈ es) : At input (at_ e) e.2 := by
    obtain ⟨room,positive⟩ := same.sized _ _ _ _ _ _ _ (place e m)
    rw [← place_ e m]
    exact makes_at same.laid (makes e m) room positive
  have perm : (requests input out).table.Perm (es.map fun e => (at_ e,asOrder e.2)) := by
    rw [← Multiset.coe_eq_coe,requests_table,gives.rows,zero_add,Multiset.map_coe,List.map_map]
    exact congrArg _ (List.map_congr_left fun e m => entry_is (there e m))
  have apart (e) (m : e ∈ es) (f) (m' : f ∈ es) (eq : at_ e = at_ f) : e = f :=
    List.inj_on_of_nodup_map gives.once m m' (same.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (place e m) (makes e m) (place f m') (makes f m')
      ((place_ e m).trans (eq.trans (place_ f m').symm)))
  have once : (es.map at_).Nodup := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ gives.once)).mpr fun e m f m' eq => apart e m f m' eq
  -- The row of a pointer.
  have has {z file q y stored} (field : Site l s im places z file q y stored) (some_ : (x.object file).isSome = true) :
      ∃ e ∈ es, at_ e = z ∧ asOrder e.2 = order l file stored q ∧ ∀ r, e.2 = .bind r → Imported input r := by
    obtain ⟨file,q,_,stored,field,twin,o,k,j,obj',sec',start',p',place',rfl,inside,read⟩ := same.found _ _ _ _ _ field some_
    rw [← twin]
    obtain ⟨r,makes',has⟩ := gives.all o k j obj' sec' start' p' trivial place'
    obtain ⟨target,names,is,descriptor⟩ := read.target
    have fits := row_right same.laid makes' names read.arch same.pie read.addend (same.sized _ _ _ _ _ _ _ place').1 (same.sized _ _ _ _ _ _ _ place').2 descriptor
    have wants : orderBy x (shares l) l.job.resolved.follow target (MachoLink.Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend) =
        some (order l file stored q) := by
      cases e : q.target with
      | section_ n => rw [e] at is; rw [is]; simp [orderBy,order,e]
      | symbol n =>
        rw [e] at is
        obtain ⟨r,rfl,stands⟩ := is
        rw [MachoLink.Bald.orderBy_is same.fits stands (home_of plain field e)]
        simp [order,e]
    rw [wants] at fits
    rcases fits with ⟨_,out_⟩ | ⟨r,rfl,here_,is⟩
    · exact absurd inside out_
    · have mem := has r rfl
      refine ⟨_,mem,?_,is,by rintro r rfl; exact imported_is makes' names⟩
      have := there _ mem
      cases r <;> exact Option.some.inj (this.symm.trans here_)
  -- The pointer of a row.
  have back (e) (m : e ∈ es) : ∃ file q y stored, Site l s im places (at_ e) file q y stored ∧ (x.object file).isSome = true := by
    obtain ⟨file,q,y,stored,field⟩ := same.back _ _ _ _ _ _ _ _ (place e m) (makes e m)
    rw [place_ e m] at field
    exact ⟨file,q,y,stored,field⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · exact (perm.map (·.1)).nodup_iff.mpr (by rw [List.map_map]; exact once)
  · intro z file q y stored field some_
    obtain ⟨e,m,rfl,is,_⟩ := has field some_
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨e,m,Prod.ext rfl is⟩)
  · intro z o mem
    obtain ⟨e,m,is⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    cases is
    obtain ⟨file,q,y,stored,field,some_⟩ := back e m
    obtain ⟨f,m',eq,is,_⟩ := has field some_
    obtain rfl := apart f m' e m eq
    exact ⟨file,q,y,stored,field,some_,is⟩
  · intro z o mem i a at' lo hi
    obtain ⟨e,m,is⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    cases is
    rw [← place_ e m] at lo hi ⊢
    obtain ⟨file,q,y,stored,field⟩ := same.else_ _ _ _ _ _ _ _ _ (place e m) (makes e m) i a at' lo hi
    exact ⟨file,q,y,stored,field⟩
  · intro r mem
    have : Row.bind r ∈ rows out := by simp [rows,mem]
    rw [gives.rows,zero_add,Multiset.mem_coe] at this
    obtain ⟨e,m,is⟩ := List.mem_map.mp this
    obtain ⟨file,q,y,stored,field,some_⟩ := back e m
    obtain ⟨f,m',eq,_,known⟩ := has field some_
    obtain rfl := apart f m' e m eq
    exact known r is
#print axioms table_right
end MachoPointerStage
