import DriverObjectIdBridge

/-! Size and index obligations for ObjectNames. The byte cutoff is the
one in ParseClaim.indexed. Only products require the 64-bit host. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverObjectIdBridge
open bald_input_parse_groups
open Relr.Elf.Objects (readInfoAs)

theorem product (wide : System.Platform.numBits = 64) {n m : Nat} (le : n ≤ m) (small : m < 2^32) :
    n * m ≤ Std.Usize.max := by
  have bound : m ≤ 4294967295 := by omega
  exact (Nat.mul_le_mul (le.trans bound) bound).trans (by simp [Std.Usize.max,Std.Usize.numBits,wide])

variable {σ : Type} [Foreign σ] [Calls σ]

/-- For a requested signature row in the parser's own group list, recover
the header and the machine index. No premise about a successful header
lookup, number of sections, sizes of groups, or scratch space. -/
theorem recorded_at (wide : System.Platform.numBits = 64) (ids : Ids σ)
    {d : Slice Std.U8} {hs scan t storage keys lookup o ct f} {a : bald_input_types.ObjectFile (σ := σ)}
    (ob : ObjectOf d hs scan t a) (g : GroupsOf storage d scan t keys lookup a o true ct)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (size : (bytes d.val).size < 2^32) (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (cached : AllCached o (alloc.vec.Vec.deref scan.groups))
    {n : Nat} {m id} (get : ct.signatures.val[n]? = some m)
    (nth : (wanted a.sections.val false scan.groups.val)[n]? = some id) :
    AtSection a.sections f id.val id ∧ ∃ x, a.sections.val[id.val]? = some x ∧ x.sh_type.val = 17 ∧
      Known o x.sh_info.val m := by
  obtain ⟨_,_,fits,few⟩ := limits ob read size
  rw [bytes_size] at size
  have listed := ob.seen.groups (by omega)
  have mem : id ∈ scan.groups.val := (List.mem_filter.mp (List.mem_of_getElem? nth)).1
  have found : id.val ∈ scan.groups.val.map (·.val) := List.mem_map_of_mem mem
  rw [listed] at found
  have lt := List.mem_range.mp (List.mem_filter.mp found).1
  have here := List.getElem?_eq_getElem lt
  obtain ⟨other,at_⟩ := section_at ob read (by rw [bytes_size]; exact size) lt
  have sameId : other = id := UScalar.eq_of_val_eq at_.1.value
  obtain ⟨inside,kinds⟩ := group_headers ob read size
  have count : scan.groups.val.length ≤ d.val.length := by
    rw [← List.length_map (·.val),listed]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]
    omega
  have plain : (alloc.vec.Vec.deref scan.groups).val = scan.groups.val := by simp [alloc.vec.Vec.deref]
  refine ⟨sameId ▸ at_,_,here,kinds _ mem _ here,?_⟩
  have known := recorded ids (by rw [g.sections]; exact few) (g.storage ▸ gnu)
    (by rw [g.sections,g.data]; exact inside) (by rw [g.sections,plain]; exact kinds)
    (by rw [plain,g.data]; exact product wide count size) cached g.run get
    (id := id) (by rw [g.sections,plain]; exact nth) (by rw [g.sections]; exact here)
  rwa [ParseRun.widened] at known

/-- The keys are determined by the storage, so the two row relations
use one lookup, including when different calls supply the keys. -/
theorem lookup_law {storage keys} (h : KeysOf (σ := σ) storage keys) :
    ∀ k, KeysOf (σ := σ) storage k → Names (lookOf keys) k := by
  obtain ⟨owner,hashing,a,b,c⟩ := h
  rintro k ⟨owner',hashing',a',b',c'⟩
  cases ParseRun.same (a.symm.trans a')
  cases ParseRun.same (b.symm.trans b')
  cases ParseRun.same (c.symm.trans c')
  exact names_hold _

/-- The metas and groups fields of Indexed for one successful object.
The group count and file length need no separate arithmetic hypotheses. -/
theorem object_rows (wide : System.Platform.numBits = 64) (layouts : Layouts σ) (ids : Ids σ)
    {τ : Type} [bald_output_apply_types.Foreign τ] {u : BaldStage.Parsed τ}
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (cache : CacheHolds storage options a) (before : ScanHolds storage options a)
    (size : (bytes d.val).size < 2^32)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (same_ : Carried a u.file) (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow)
    (groups : u.file.comdat_groups.val = a.comdat_groups.val.map groupRow)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ keys, KeysOf (σ := σ) storage keys ∧
      List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = (lookOf keys).hash s.name ∧
        m.h.val % 16 = (lookOf keys).route s.name) u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val) ∧
      List.Forall₂ (BaldStage.SameGroup (lookOf keys) (bytes d.val) f) u.file.comdat_groups.val
        (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  obtain ⟨_,_,_,_,_,keys,_,_,_,_,_,g,_⟩ := object_run layouts gnu run read
  rw [bytes_size] at size
  have law := lookup_law g.hashing
  refine ⟨keys,g.hashing,object_file_names layouts gnu law cache before size run same_ carried read,?_⟩
  rw [groups]
  exact object_file_groups layouts ids gnu law validation cache before size
    (product wide (Nat.le_refl _) size) run same_ read

#print axioms recorded_at
#print axioms lookup_law
#print axioms object_rows
end bald_input_parse.DriverObjectIdBridge
