import DsoListed
import DsoSymtab
import DsoSections

/-! The symbols of a library, from its file to the definitions that a lookup uses. -/
open Aeneas Aeneas.Std Result ParseRun HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym Shdr Phdr)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the proofs assume of two functions that allocate: a new cell is empty, and a copy has the same values. -/
structure Allocates (σ : Type) [Foreign σ] [Calls σ] (content : cell.MapCell (σ := σ) → Option Map) : Prop where
  fresh : ∀ c, cell.MapCell.new = ok c → content c = none
  copied : ∀ {T : Type} {copy : core.marker.Copy T} {st s s'}, bald_input_storage.LinkStorage.copy_slice (σ := σ) copy st s = ok s' → s' = s

/-- The definitions come from these tables of the file. -/
structure Read (content : cell.MapCell (σ := σ) → Option Map) (l : Library (σ := σ)) (h : Shdr) (t : Tables) (d : Definitions (σ := σ))
    (s : Source (σ := σ)) : Prop where
  found : Found (σ := σ) l.data.val l.ehdr l.sections.val h (l.versym.map Slice.len) t
  source : d.source = some s
  /-- `keys` walks the list of the parser as long as nobody has changed the definitions. -/
  unedited : d.edited = false
  empty : content d.map = none
  syms : s.lookup.syms = t.syms
  strtab : s.lookup.strtab = t.strtab
  versym : s.lookup.versym = l.versym
  versions : s.lookup.versions = l.versions
  first : s.lookup.first_global.val = h.sh_info.val
  sparc : s.lookup.sparc = true ↔ l.ehdr.e_machine = bald_elf_types.EM_SPARCV9
  sections : s.sections = l.sections
  relro : s.relro.val = guarded l.phdrs.val
  hash : ∀ g, s.lookup.hash = some g → 64#u8 ∉ s.lookup.strtab.val ∧ t.hash = some g
  /-- The keys are the names of all symbols but the first in order, and behind them the names with versions. -/
  rows : s.list.rows.map (fun r => (r.1.val,r.2.val)) = (List.range' 1 (t.syms.val.length - 1)).flatMap (plainAt s.lookup) ++
    (List.range' 1 (t.syms.val.length - 1)).flatMap (versionedAt s.lookup)
  listed : (∀ y, t.syms.val[0]? = some y → ¬ Shown s.lookup 0 y) → Listed s.lookup s.list
  made : Made s

theorem lazy_ok {content} (allocates : Allocates σ content) {par storage lookup sections relro any keys d}
    (run : Definitions.lazy (σ := σ) par storage lookup sections relro any keys = ok d) :
    ∃ list s, keys.finish (σ := σ) par storage = ok list ∧ d.source = some s ∧ content d.map = none ∧ s.lookup = lookup ∧ s.sections = sections ∧
      s.relro = relro ∧ s.list = list ∧ Made s ∧ d.edited = false := by
  unfold Definitions.lazy at run
  peel run with list finished
  peel run with syms read
  peel run with records made
  peel run with o one
  peel run with ro two
  peel run with mc cell_
  peel run with a arc
  peel run with ro1 three
  cases same run
  have := same arc
  subst this
  exact ⟨list,_,finished,rfl,allocates.fresh _ cell_,rfl,rfl,rfl,rfl,⟨storage,by rw [← same read] at made; exact made⟩,rfl⟩

theorem trusted_ok {syms : Slice Sym} {l : Lookup} {strtab : Slice Std.U8} {g}
    (test : Lookup.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once (σ := σ) (syms,l,strtab) g = ok true) :
    64#u8 ∉ strtab.val := by
  unfold Lookup.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GnuHashBool.call_once at test
  peel test with trusted ask
  rcases tested test with ⟨_,test⟩ | ⟨_,test⟩
  · peel test with n offset
    peel test with least min_
    peel test with r any_
    obtain ⟨b1,_⟩ := r
    rcases tested test with ⟨_,test⟩ | ⟨_,test⟩
    · cases same test
    · peel test with at_ look
      have none_ := same test
      rw [← same look] at none_
      intro mem
      have : strtab.val.findIdx (· == 64#u8) < strtab.val.length := List.findIdx_lt_length_of_exists ⟨_,mem,by simp⟩
      simp [this] at none_
  · cases same test

theorem lookup_ok {syms strtab versym versions first machine hash l}
    (run : Lookup.new (σ := σ) syms strtab versym versions first machine hash = ok l) :
    l.syms = syms ∧ l.strtab = strtab ∧ l.versym = versym ∧ l.versions = versions ∧ l.first_global = first ∧
      (l.sparc = true ↔ machine = bald_elf_types.EM_SPARCV9) ∧ ∀ g, l.hash = some g → 64#u8 ∉ strtab.val ∧ hash = some g := by
  unfold Lookup.new at run
  peel run with o keep
  cases same run
  refine ⟨rfl,rfl,rfl,rfl,rfl,by simp,fun g is => ?_⟩
  change o = some g at is
  subst is
  cases hash with
  | none => cases same keep
  | some g' =>
    peel keep with b test
    cases b with
    | false => cases same keep
    | true => cases same keep; exact ⟨trusted_ok test,rfl⟩

theorem each_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by cases same h; exact .nil
  | x :: xs, ys, h => by
    unfold bald_par.each at h
    peel h with y one
    peel h with zs rest
    cases same h
    exact .cons one (each_all rest)

theorem lengths {T : Type} {v : Option (Slice T)} {o}
    (h : core.option.Option.map (P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceUsize T) v (fun s => ok (Slice.len s)) = ok o) :
    o = v.map Slice.len := by
  unfold core.option.Option.map at h
  cases v with
  | none => exact (same h).symm
  | some w =>
    peel h with n one
    have one : ok (Slice.len w) = ok n := one
    cases same one
    exact (same h).symm

theorem read_symbols_ok (host : Host σ) (joins : Joins σ) (concats : Concats σ) (layout : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf) {content}
    (allocates : Allocates σ content) {l : Library (σ := σ)} (small : l.data.val.length < 24 * 2^32) {par h symbols refs symbols' refs'}
    (run : l.read_symbols (σ := σ) par h symbols refs = ok (.Ok (),symbols',refs')) :
    ∃ t s, Read content l h t symbols'.defs s ∧ (l.lld = false → ∃ asks, named_refs refs' = named_refs refs ++ asks ∧
      Asked s.lookup (needsOf l).val (List.range' 1 (t.syms.val.length - 1)) asks) := by
  unfold Library.read_symbols at run
  peel run with o lens
  peel run with r tables
  peel run with cf go
  obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    peel run with r1 back
    cases same run
    exact (residual back).elim
  have found := dynsym_ok host layout tables
  peel run with first cast
  have first_ : first.val = h.sh_info.val := by rw [← same cast]; exact widened _
  peel run with lookup new
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := lookup_ok new
  peel run with v runs
  peel run with r1 join
  peel run with cf1 go1
  obtain ⟨part,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr =>
    peel run with r2 back
    cases same run
    exact (residual back).elim
  have count : (Slice.len t.syms).val = t.syms.val.length := by simp
  have few : t.syms.val.length < 2^32 := by
    have := found.rows.fits; omega
  obtain ⟨rs,each_,ends,cover⟩ := in_runs_ok (by have := l.data.property; have := found.rows.fits; have := host.wide; scalar_tac) runs
  have collected : Collected ⟨l,t.syms,t.strtab,first⟩ lookup (List.range' 1 (lookup.syms.val.length - 1)) part := by
    rw [a1,← count,← cover,List.flatMap_def]
    refine joined_ok (ranges := rs.map spanned) ?_ join
    have all := List.forall₂_iff_get.mp (each_all each_)
    refine List.forall₂_iff_get.mpr ⟨by rw [List.length_map]; exact all.1.symm,fun j h1 h2 => ?_⟩
    rw [List.length_map] at h2
    have one := all.2 j h2 h1
    intro part is
    rw [is] at one
    have mem : rs.get ⟨j,h2⟩ ∈ rs := List.get_mem _ _
    have := scan_ok host joins concats (l := lookup) ⟨a2,a3,a4,a5,a6⟩ a1 few (by rw [← count]; exact ends _ mem) one
    simpa using this
  peel run with v1 ranges
  peel run with relro1 copy
  peel run with hashed has
  peel run with v2 more_
  peel run with refs1 more2
  peel run with d lazy
  peel run with base start
  obtain ⟨list,s,finished,b1,b2,b3,b4,b5,b6,b7,b8⟩ := lazy_ok allocates lazy
  have done_ : Read content l h t d s := by
    refine ⟨?_,b1,b8,b2,by rw [b3,a1],by rw [b3,a2],by rw [b3,a3],by rw [b3,a4],by rw [b3,a5,first_],by rw [b3]; exact a6,b4,
      by rw [b5,allocates.copied copy,bald_dso_definitions.deref_val,relro_ok ranges],?_,?_,?_,b7⟩
    · rw [← lengths lens]; exact found
    · intro g is; rw [b3] at is ⊢; rw [a2]; exact a7 g is
    · rw [again] at finished
      rw [b3,b6,← a1,← collected.names,← collected.written]
      exact (finish_ok joins finished collected.sound).2.2
    · intro zero
      rw [b3] at zero ⊢
      rw [b6]
      obtain ⟨_,_,_,_,_,last⟩ := found.names
      rw [again] at finished
      exact listed_ok joins ⟨by rw [a2]; exact last,by rw [a1]; exact zero⟩ finished collected.sound collected.names collected.written
  refine ⟨t,s,?_⟩
  have asks_ : l.lld = false → ∃ asks, named_refs refs1 = named_refs refs ++ asks ∧
      Asked s.lookup (needsOf l).val (List.range' 1 (t.syms.val.length - 1)) asks := fun gnu =>
    ⟨_,by rw [named_refs,extend_ok more2,List.map_append]; rfl,by rw [b3,← a1]; exact collected.asks gnu⟩
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with w any_
      cases same run; exact ⟨done_,asks_⟩
    · cases same run; exact ⟨done_,asks_⟩
  · peel run with w any_
    cases same run; exact ⟨done_,asks_⟩

#print axioms read_symbols_ok

end bald_dynamic
