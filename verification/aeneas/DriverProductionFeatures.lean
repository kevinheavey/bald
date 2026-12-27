import DriverProductionFeaturesRaw
import DriverProductionFeaturesTables
import DriverScanSeeds

/-! Carry the two-byte feature word from each GNU object_file result
through BaldStage.Parsed to the actual files in DriverScanSeeds.Inputs.
The scan catalog abstracts the word, so its representation and the
choice of observer are explicit. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures
open bald_input_parse.bald_input_facts.symbol_features
open DriverScanSeeds

variable {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]

set_option maxHeartbeats 1500000 in
/-- Independently of the raw domain, the cached bit tests exactly the
symbol types returned by a successful GNU read, including undefined rows. -/
theorem object_exact {par storage options} {nm : Str} {d : Slice Std.U8} {a}
    (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    hasIfunc a.symbol_features = a.symbols.val.any resolver := by
  unfold object_file at run
  peel run with b _b
  skip run with _missing
  iterate 3 peel run with _v _e
  peel run with r _parse
  pass run with hs eq
  subst eq
  peel run with probe _p
  peel run with r _scanned
  obtain ⟨r,hs'⟩ := r
  pass run with result e
  subst e
  cases result with
  | Lto => cases same run
  | Unaligned => cases same run
  | Object scan =>
    replace run := (tested run).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,run⟩ := run
    peel run with r call
    pass run with t eq
    subst eq
    rw [gnu] at call
    iterate 2 peel run with _v _e
    pass run with _v _r
    peel run with _v _e
    pass run with p _p
    iterate 3 peel run with _v _e
    pass run with _v _d
    iterate 10 peel run with _v _e
    pass run with _v _ct
    peel run with _v _e
    pass run with _v _c
    iterate 15 peel run with _v _e
    peel run with t1 tls
    peel run with s3 _s
    peel run with t2 purecode
    cases same run
    exact (pure_kept purecode).trans ((tls_kept tls).trans (tables call))

theorem object_ordinary (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a}
    (gnu : options.lld = false) (reg : DriverGnuDomain.regular (bytes d.val) = true)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    hasIfunc a.symbol_features = false := by
  rw [object_exact gnu run,List.any_eq_false]
  intro s mem
  simp [resolver,(object_bounded layouts gnu reg run s mem).noIFunc]

variable {τ : Type} [bald_reloc_scan_x86_64.Foreign τ]

/-- Carried covers the parser's symbol rows but omits the cached word.
Require transport of the entire word, including all unrelated bits. -/
def ParsedBy (σ : Type) [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
    (decode : SharedTypes.Foreign.SymbolFeatures (model := τ) → SymbolFeatures)
    (raw : BaldStage.Given) (u : BaldStage.Parsed τ) : Prop :=
  ∃ par storage, ∃ (nm : Str) (d : Slice Std.U8), ∃ options a,
    raw.bytes = bytes d.val ∧ options.lld = false ∧
    object_file (σ := σ) par storage nm d options = ok (.Ok (some a)) ∧
    Carried a u.file ∧ decode u.file.symbol_features = a.symbol_features

variable {decode : SharedTypes.Foreign.SymbolFeatures (model := τ) → SymbolFeatures}
  {xs : List BaldStage.Given} {us : List (BaldStage.Parsed τ)}

/-- Without regularity, the scan sees exactly the disjunction over the
carried rows. This also covers IFUNCs in files other than p.obj. -/
theorem context_exact (p : Inputs τ)
    (test : p.hasIfunc = hasIfunc ∘ decode)
    (files : p.options.files.val = us.map BaldStage.Parsed.file)
    (runs : List.Forall₂ (ParsedBy σ decode) xs us) :
    (context p).has_ifuncs = us.any (fun u => u.file.symbols.val.any
      (fun s => decide (s.st_info.val % 16 = 10))) := by
  change p.options.files.val.any (fun f => p.hasIfunc f.symbol_features) = _
  rw [files,test]
  clear files test
  induction runs with
  | nil => rfl
  | cons row _ ih =>
    obtain ⟨_,_,_,_,_,_,_,gnu,run,carried,word⟩ := row
    simp only [List.map_cons,List.any_cons,Function.comp_apply,word,object_exact gnu run,
      carried.symbols,List.any_map]
    rw [List.any_map] at ih
    exact congrArg (fun b => _ || b) ih

/-- The file list may repeat objects and names. No assumption about
resolution, successful selection, or the existence of definitions. -/
theorem ordinary (layouts : Layouts σ) (p : Inputs τ)
    (test : p.hasIfunc = hasIfunc ∘ decode)
    (files : p.options.files.val = us.map BaldStage.Parsed.file)
    (regular : ∀ x ∈ xs, DriverGnuDomain.regular x.bytes = true)
    (runs : List.Forall₂ (ParsedBy σ decode) xs us) :
    ∀ file ∈ p.options.files.val, p.hasIfunc file.symbol_features = false := by
  rw [files,test]
  clear files test
  induction runs with
  | nil => simp
  | @cons x u xs us row _ ih =>
    obtain ⟨_,_,_,_,_,_,eq,gnu,run,_,word⟩ := row
    have reg := regular x (.head _)
    rw [eq] at reg
    intro file mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [Function.comp_apply,word]
      exact object_ordinary layouts gnu reg run
    · exact ih (fun y hy => regular y (.tail _ hy)) file tail

theorem context_clear (layouts : Layouts σ) (p : Inputs τ)
    (test : p.hasIfunc = hasIfunc ∘ decode)
    (files : p.options.files.val = us.map BaldStage.Parsed.file)
    (regular : ∀ x ∈ xs, DriverGnuDomain.regular x.bytes = true)
    (runs : List.Forall₂ (ParsedBy σ decode) xs us) :
    (context p).has_ifuncs = false := by
  apply List.any_eq_false.mpr
  intro file mem
  simp [ordinary layouts p test files regular runs file mem]

#print axioms object_exact
#print axioms object_ordinary
#print axioms context_exact
#print axioms ordinary
#print axioms context_clear
end LinkReference.Equivalence.DriverProductionFeatures
