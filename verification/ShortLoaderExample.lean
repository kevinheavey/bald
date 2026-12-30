import SystemImportMeans
import ShortRequestProofs

/-! A real file that meets all premises of `requests_` and `orders_checked` at once: a PIE with a loader that calls `f` of a shared library. The Lean linker made it
(`SystemImport`), and it means what its command asks for (`SystemImport.means`). -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Both descriptions read the same bytes, and the file is one number for the evaluation.
theorem short_byte (b : ByteArray) (i : Nat) : Short.byte b i = bytes b i := (Short.byte_eq b i).symm
attribute [cbv_opaque] Short.byte
attribute [cbv_eval] short_byte

/-- The definition with tests, which evaluate. -/
theorem own_tests (x : Short.Inputs) (n : Short.Name) : Short.ownDefinition x n =
    let raw := x.filter (!·.shared)
    let y := Short.objects x
    let all := (List.range raw.size).flatMap fun o => (List.range raw[o]!.symbols.size).filterMap fun i =>
      let s := y[o]!.symbols[i]!
      if s.name == n && Short.strength y o s != 0 then some (Short.strength y o s,s.kind,raw[o]!.symbols[i]!.name) else none
    (all.find? (·.1 == Short.strongest y n)).map (·.2) := by
  unfold Short.ownDefinition
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]

evaluated shortObject : Short.Object := Short.readObject mo false
evaluated shortLibrary : Short.Object := (Short.readObject so false).opened
noncomputable def shortInputs : Short.Inputs := #[shortObject,shortLibrary]
def shortRequest : Short.Request := {moves := true, lld := some false, loader := some (Short.ascii "/ld.so"), settings := ["now","noexecstack"]}


/-! ## The file -/

theorem parts_ : case.knownParts = true := by decide_cbv
theorem rows_ : case.plainRows = true := by decide_cbv
theorem versions_ : case.plainVersions = true := by decide_cbv

evaluated segments_ : List Short.Header := Short.loads file
theorem elf_ : Short.num file 0 6 = 0x0102464c457f ∧ Short.num file 16 2 = 3 ∧ Short.num file 18 2 = 62 ∧ Short.num file 54 2 = 56 := by decide_cbv
theorem fits_ : ∀ h ∈ Short.loads file, h.offset % Short.page = h.address % Short.page ∧ h.stored ≤ h.size ∧ (h.stored = 0 ∨ h.offset+h.stored ≤ file.size) ∧
    (true = true ∨ 0x10000 ≤ h.address) ∧ h.address+h.size ≤ 2^46 := by rw [segments__is,file_size]; unfold segments_; decide
theorem apart_ : (Short.loads file).Pairwise fun g h => Short.up Short.page (g.address+g.size) ≤ h.address/Short.page*Short.page ∨
    Short.up Short.page (h.address+h.size) ≤ g.address/Short.page*Short.page := by rw [segments__is]; unfold segments_; decide

theorem loaded_ : Short.Loaded case true := by
  refine ⟨?_,⟨elf_,fits_,apart_⟩⟩
  have none_ : image.startup = none := by decide_cbv
  rw [← none_]
  exact views

theorem is_loaded : case.loaded = true := by decide_cbv
theorem ordered_ : Short.OrderedCase case :=
  ⟨is_loaded,ok_aliases,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_requests,ok_versioned,ok_spelled,ok_hashed,ok_headers⟩
theorem tables_ : Short.PlainTables case := ⟨parts_,rows_,versions_⟩

/-! ## The link -/

evaluated resolution : ResultOf (SystemLink.Resolved × Option SystemLink.Scripted.Source) := SystemLink.resolve o1 (SystemLink.supplied o1 inputs)
def firstOf : ResultOf (SystemLink.Resolved × Option SystemLink.Scripted.Source) → SystemLink.Resolved | .ok x => x.1 | .error _ => default
def scriptOf : ResultOf (SystemLink.Resolved × Option SystemLink.Scripted.Source) → Option SystemLink.Scripted.Source | .ok x => x.2 | .error _ => none
evaluated first : SystemLink.Resolved := firstOf resolution
theorem resolves : SystemLink.resolve o1 (SystemLink.supplied o1 inputs) = .ok (first,scriptOf resolution) := by rw [resolution_is,← first_is]; rfl
theorem completed_ : Short.Completed case o1 := ⟨o1.interp,rfl,by kernel_rfl⟩
theorem strict_ : case.options.tolerant = false ∧ case.options.ignored = [] := by decide_cbv
theorem separated_ : case.separated shortInputs (Short.lookups shortInputs shortRequest) = true := Short.separated_none (by decide_cbv)
-- The test for repeated libraries compares files.
theorem same_so : (so == so) = true := beq_self_eq_true so
attribute [local cbv_eval] same_so in
theorem linked_ : Short.Agree.link shortInputs shortRequest case first.files = true := by unfold shortInputs; decide_cbv

theorem directed_ : Short.DirectedCase case := ⟨ok_directory,ok_manners,ok_understood,ok_anchored⟩
theorem settings_ : ∀ t ∈ Short.Agree.dynamicSettings shortRequest case, t.2 = true := by
  have : (Short.Agree.dynamicSettings shortRequest case).all (·.2) = true := by decide_cbv
  exact List.all_eq_true.mp this
theorem versioned_ : Short.Agree.sameVersions shortInputs case = true := by unfold shortInputs; decide_cbv
theorem took_ : ∀ o ∈ Short.libraries shortInputs, o.member = true → o.needed ∈ Short.neededNames case.bytes := by
  have : ((Short.libraries shortInputs).all fun o => !o.member) = true := by unfold shortInputs; decide_cbv
  intro o mo yes
  have := List.all_eq_true.mp this o mo
  rw [yes] at this
  cases this

/-- The file asks the loader for what the command asks for. No name is optional here, so the linker had nothing to decide. -/
theorem requests_ : Short.Requests shortInputs shortRequest file {} :=
  loaded_.requests_ ordered_ directed_ tables_ completed_ settles rfl strict_ separated_ resolves (Short.Agree.link_sound linked_)
    (Short.Agree.dynamicSettings_sound settings_) versioned_ took_ (fun _ no => nomatch no) (fun _ no => nomatch no)

theorem orders_ : Short.Orders file := loaded_.orders_checked ordered_ tables_

/-- The clause about names isn't empty: the file has an entry for the name `f`, which it doesn't define. -/
theorem asks_f : ∃ e ∈ Short.entries file, e.symbol ≠ 0 ∧ (Short.nameRow file e.symbol).name = Short.ascii "f" ∧ (Short.nameRow file e.symbol).place = 0 := by
  have : (Short.entries file).any (fun e => e.symbol != 0 && (Short.nameRow file e.symbol).name == Short.ascii "f" && (Short.nameRow file e.symbol).place == 0) = true := by decide_cbv
  obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  exact ⟨e,mem,ok.1.1,ok.1.2,ok.2⟩
end SystemImport
