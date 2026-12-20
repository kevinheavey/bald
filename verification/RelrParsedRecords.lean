import RelrParsedDual
import RelrRustDecodeTables

/-!
The MIR reader starts from ELF bytes and the parsed program headers.
For strict images the signed implicit addends below come directly from
the manifest. This also covers an empty or physically absent RELR table.
-/
namespace Relr.Elf.Metadata

open Mapping FileHistory Store MappedHistory History Refinement RustTables

variable {b : ByteArray} {e : Parsed} {fs : List Mixed.Field}
  {ts : Tags} {k o n i j : Nat} {anchor : Nat} {out : List Observation}

theorem Rows.missing (r : Rows b 8 o n ts) (missing : ts.lookup k = none) :
    Directory.slot (bytes b) k o n = none := by
  induction r with
  | stop h =>
    rw [Directory.slot,ite_eq_left (show fetch 8 false (bytes b) _ = 0 from h)]
  | @next a n xs live _ _ ih =>
    have no : ∀ (y x : Nat), ((x,y)::xs).lookup k = none → x ≠ k ∧ xs.lookup k = none := by
      intro y x h
      rw [List.lookup_cons] at h
      cases eq : (k == x) with
      | true => rw [eq] at h; cases h
      | false =>
        rw [eq] at h
        exact ⟨fun same => by simp [same] at eq,h⟩
    obtain ⟨ne,rest⟩ := no _ _ missing
    have neq : fetch 8 false (bytes b) a ≠ k := ne
    have nz : fetch 8 false (bytes b) a ≠ 0 := live
    rw [Directory.slot,ite_eq_right nz,ite_eq_right neq]
    exact ih rest

def rawReader (b : ByteArray) (e : Parsed) :=
  raw (region e) ⟨e.segments,b.size,0,0,[]⟩ (bytes b)

theorem absent (ok : parse b = .ok e) (w : e.width = 8) (abs : e.relr = none) (kind : Nat) :
    tableMir (rawReader b e) = some .missing ∧ relativesMir (rawReader b e) kind = some [] := by
  obtain ⟨_,s⟩ := parse_sound ok
  have spec := s.packed
  have rs := s.rows
  rw [w] at rs
  rw [abs,TableSpec] at spec
  have miss : (region e).locate (bytes b) 36 = none := rs.missing spec.1
  have h : tableMir (rawReader b e) = some .missing := by
    simp only [tableMir, rawReader, raw, Option.bind_eq_bind, Option.bind_some, tagsMir, miss]
    rfl
  exact ⟨h,by rw [relativesMir,h]; rfl⟩

/-- For an arbitrary successfully parsed metadata block with RELR, the
checked decoder can still fail. Precisely the incremental wire test
determines this outcome, even with an unusual or malformed payload. -/
theorem present {t : Table} (ok : parse b = .ok e) (w : e.width = 8)
    (haveTable : e.relr = some t) :
    ∃ a n,
      (region e).locate (bytes b) 36 = some a ∧
      (region e).locate (bytes b) 35 = some n ∧
      tableMir (rawReader b e) = some
        (match readIncremental (payload b e.relr) with
        | none => .malformed
        | some sites => .found (a-8,n-8) sites) := by
  obtain ⟨_,s⟩ := parse_sound ok
  have spec := s.packed
  rw [haveTable,TableSpec] at spec
  obtain ⟨i,addr⟩ := s.located w spec.1
  obtain ⟨j,size⟩ := s.located w spec.2.1
  obtain ⟨atAddr,fit⟩ := mapRange_sound spec.2.2.2.2.1
  have a : fetch 8 false (bytes b) (e.dynamic.offset+i) = t.address := addr.value
  have n : fetch 8 false (bytes b) (e.dynamic.offset+j) = t.size := size.value
  have len : (read (bytes b) t.offset t.size).length < 2^64 := by
    have h := s.small
    rw [read_length]
    omega
  have decoded := RustDecode.decode_exact _ (file_octets b t.offset t.size) len
  refine ⟨_,_,addr.located,size.located,?_⟩
  simp [rawReader,raw,tableMir,tagsMir,addr.located,size.located,a,n,atAddr,fit,decoded,haveTable,payload]
  cases readIncremental (read (bytes b) t.offset t.size) <;> rfl

def implicitFields (fs : List Mixed.Field) := fs.filter fun f => f.kind == .implicit

def requested (kind : Nat) (fs : List Mixed.Field) : List Rela :=
  (implicitFields fs).map fun f => ⟨f.site,0,kind,signed f.addend⟩

private theorem actual (m : Manifest b e fs) {f : Mixed.Field} (hf : f ∈ implicitFields fs) :
    memory 8 false (layout (toMap b e fs i j)) (bytes b) f.site = f.addend := by
  obtain ⟨mem, implicit⟩ := List.mem_filter.mp hf
  have site : f.site ∈ fields fs := List.mem_map.mpr ⟨f,mem,rfl⟩
  obtain ⟨off,eq,_⟩ := m.fieldAt site
  have good : Mixed.sourceOk 8 (field b e) f :=
    List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp m.mixed).1).2 f mem
  have readField : field b e f.site = some (number b off 8) := by
    simp [field,Elf.word,m.width,eq]
  have expected := (Bool.and_eq_true _ _).mp good
  have signedValue := expected.2
  rw [readField] at signedValue
  have isImplicit : f.kind = .implicit := eq_of_beq implicit
  have v : number b off 8 = f.addend := by simpa [isImplicit] using signedValue
  simp only [memory,toMap,layout,ite_eq_left site,offset,(mapRange_sound eq).1,Option.getD_some]
  exact v

theorem signed_records (ok : audit b fs true true anchor = .ok (e,out))
    (w : e.width = 8) (kind : Nat) :
    relativesMir (rawReader b e) kind = some (requested kind fs) := by
  obtain ⟨ts,s⟩ := parse_sound (audit_sound ok).1
  obtain ⟨m,has⟩ := manifest ok w
  obtain ⟨i,j,c⟩ := checkpoint s m has
  let d := toMap b e fs i j
  have opened := Directory.parse_exact (s := disk b) (m := d) c.tagged rfl c.visible
  rw [c.opened] at opened
  have valid := validBytes 8 false (Decisions.entries 8 (plan b e fs d))
  have decoded := (congrArg readIncremental (m.render d)).trans m.incremental
  have exactRecords := (parsed_records _ d _ _ kind _ c.check s.small opened valid decoded
    (manifest_covers fs)).2
  refine exactRecords.trans (congrArg some ?_)
  simp only [records,requested,packedSites,List.map_map,Function.comp_def,implicitFields]
  apply List.map_congr_left
  intro f mem
  exact congrArg (fun x => Rela.mk f.site 0 kind (signed x)) (actual (i := i) (j := j) m mem)


/-- Start from a strictly audited bytestring. All admissible histories
and worker schedules agree on the same final disk. Its cold MIR read
recovers the signed forecast words whenever the cursor is representable.
A cursor overflow has a precise result as well. The loader statement
concerns packed actions, before any residual RELA applications. -/
theorem publication (ok : audit b fs true true anchor = .ok (e,out))
    (w : e.width = 8) (kind : Nat) :
    ∃ i j, let d := toMap b e fs i j
      let initial := plan b e fs d
      relativesMir (rawReader b e) kind = some (requested kind fs) ∧
      ∀ rs : List Request,
        (∀ r ∈ rs, permitted 8 d r ∧ Directory.Keeps (region e) (layout d) r) →
        let forecast := Decisions.forecast 8 false initial (rs.map (command 8 (layout d)))
        let last := forecast.1
        let sites := canonical last.sites
        let accept := readable none (Decisions.entries 8 last)
        ∃ final : Disk,
          Directory.runRaw (region e) e.segments b.size (fields fs) (bytes b) rs =
            some (final.bytes, forecast.2) ∧
          (∀ choose, scheduledRun 8 false (layout d) choose 0 (disk b) rs = some (final, forecast.2) ∧
            ∀ p, events p (trace 8 false (layout d) choose 0 (disk b) rs) =
              events p (forecastWrites 8 false (layout d) initial rs)) ∧
          tableMir (raw (region e) d final.bytes) = some
            (if accept then .found ((layout d).addrTag-8,(layout d).sizeTag-8) sites else .malformed) ∧
          relativesMir (raw (region e) d final.bytes) kind = some
            (if accept then records kind last.words sites else []) ∧
          ∀ bias, let loaded := loadFile 8 false (direct d) bias (image d final)
            virtual d (loadFile 8 false (layout d) bias final) = loaded ∧
            memory 8 false (direct d) loaded =
              freshLoader 8 bias (freshInitial last.sites last.words) := by
  obtain ⟨_,s⟩ := parse_sound (audit_sound ok).1
  obtain ⟨m,has⟩ := manifest ok w
  obtain ⟨i,j,c⟩ := checkpoint s m has
  let d := toMap b e fs i j
  let initial := plan b e fs d
  refine ⟨i,j,signed_records ok w kind,?_⟩
  intro rs allowed
  have opened := (reopen_virtual c.check false c.visible).trans c.opened
  obtain ⟨final,run,parsed,_,scheduled,_,_,loads⟩ :=
    EndToEnd.publication d c.check _ (disk b) c.visible rfl c.tagged c.reserved initial c.valid
      c.covered opened rs allowed
  have valid := (Decisions.checkpoint 8 (.inr rfl) false initial c.valid
    (rs.map (command 8 (layout d)))).2
  have ready := fun r hr => ready_of_permitted c.check r (allowed r hr).1
  have covered := forecast_covered 8 false _ initial c.covered rs ready
  obtain ⟨tables,relatives⟩ := checkpoint_records (region e) d final.bytes kind c.check
    s.small _ valid covered parsed
  exact ⟨final,run,scheduled,tables,relatives,loads⟩

end Relr.Elf.Metadata
