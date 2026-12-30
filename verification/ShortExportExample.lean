import SystemExportMeans
import ShortLoaderExample
import ShortLaidProofs

/-! A real shared library that meets all premises of `exports_checked` at once. It has a version script, a function that others find, one that they don't, a thread-local variable and a
constructor. The Lean linker made it (`SystemExport`), and it means what its command asks for (`SystemExport.means`). -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

attribute [cbv_opaque] Short.byte
attribute [cbv_eval] SystemImport.short_byte

evaluated shortObject : Short.Object := Short.readObject eo false
noncomputable def shortInputs : Short.Inputs := #[shortObject]
def shortRequest : Short.Request := {shared := true, collect := true, lld := some false, settings := ["noexecstack"], script := some script}

/-! ## The file -/

theorem parts_ : case.knownParts = true := by decide_cbv
theorem rows_ : case.plainRows = true := by decide_cbv
theorem versions_ : case.plainVersions = true := by decide_cbv
theorem tables_ : Short.PlainTables case := ⟨parts_,rows_,versions_⟩

evaluated segments_ : List Short.Header := Short.loads file
theorem elf_ : Short.num file 0 6 = 0x0102464c457f ∧ Short.num file 16 2 = 3 ∧ Short.num file 18 2 = 62 ∧ Short.num file 54 2 = 56 := by decide_cbv
theorem fits_ : (Short.loads file).all (fun h => decide (h.offset % Short.page = h.address % Short.page ∧ h.stored ≤ h.size ∧ (h.stored = 0 ∨ h.offset+h.stored ≤ file.size) ∧
    (true = true ∨ 0x10000 ≤ h.address) ∧ h.address+h.size ≤ 2^46)) = true := by decide_cbv
theorem apart_ : (Short.loads file).Pairwise fun g h => Short.up Short.page (g.address+g.size) ≤ h.address/Short.page*Short.page ∨
    Short.up Short.page (h.address+h.size) ≤ g.address/Short.page*Short.page := by rw [segments__is]; unfold segments_; decide

theorem loaded_ : Short.Loaded case true := by
  refine ⟨?_,⟨elf_,fun h mem => of_decide_eq_true (List.all_eq_true.mp fits_ h mem),apart_⟩⟩
  have none_ : image.startup = none := by decide_cbv
  rw [← none_]
  exact views

theorem is_loaded : case.loaded = true := by decide_cbv
theorem ordered_ : Short.OrderedCase case :=
  ⟨is_loaded,ok_aliases,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_requests,ok_versioned,ok_spelled,ok_hashed,ok_headers⟩

/-! ## The inputs -/

evaluated shortObjects : Short.Inputs := Short.objects shortInputs

/-- What holds for all pairs of a table, one by one. -/
theorem all_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {m : Std.HashMap α β} {k : α} {v : β} {f : α × β → Bool} (one : f (k,v) = true)
    (rest : m.toList.all f = true) : (m.insert k v).toList.all f = true := by
  rw [List.all_eq_true] at rest ⊢
  rintro ⟨a,b⟩ mem
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some,Std.HashMap.getElem?_insert] at mem
  split at mem
  · rename_i e; cases mem; rw [← beq_iff_eq.mp e]; exact one
  · exact rest _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem)

attribute [cbv_eval] Std.HashSet.toList_emptyWithCapacity

theorem near_ : case.places.base.toList.all (·.2 ≤ 2^46) = true := by
  change places.base.toList.all _ = true
  unfold places
  exact all_insert (by decide) (all_insert (by decide) (all_insert (by decide) (all_insert (by decide) (by rw [Std.HashMap.toList_emptyWithCapacity]; rfl))))
theorem low_ : case.low = true := by
  unfold Case.low
  rw [near_]
  decide_cbv
theorem addresses_ : ∀ t ∈ Short.Agree.addresses shortObjects case, t.2 = true := by
  have : (Short.Agree.addresses shortObjects case).all (·.2) = true := by
    unfold Short.Agree.addresses
    rw [low_]
    decide_cbv
  exact List.all_eq_true.mp this
theorem sources_ : ∀ t ∈ Short.Agree.sources shortObjects case (Short.dropped shortObjects), t.2 = true := by
  have : (Short.Agree.sources shortObjects case (Short.dropped shortObjects)).all (·.2) = true := by decide_cbv
  exact List.all_eq_true.mp this
theorem laid_ : Short.LaidCase (Short.objects shortInputs) case := by
  rw [shortObjects_is]
  exact ⟨ok_sections,ok_listed,ok_apart,by decide_cbv,sources_,addresses_⟩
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
attribute [local cbv_eval] own_tests
theorem wanted_ : Short.Agree.exported (Short.Agree.exporting shortInputs shortRequest case) case (Short.storageOf case.link (Short.objects shortInputs).size) = true := by decide_cbv
theorem honest_ : Short.Agree.honest (Short.Agree.exporting shortInputs shortRequest case) case (Short.storageOf case.link (Short.objects shortInputs).size) = true := by decide_cbv

/-- Others find the names in the library that they have to find, and no others. -/
theorem exports_ : Short.Exports shortInputs shortRequest file (Short.laidOf (Short.objects shortInputs) case) :=
  loaded_.exports_checked ordered_ tables_ ok_exports laid_ (by decide_cbv) wanted_ honest_

/-- They find `f`, with the version `V`. -/
theorem shows_f : ∃ t ∈ Short.tables file, ∃ j ∈ t (Short.ascii "f"), (Short.nameRow file j).place ≠ 0 ∧ (Short.nameRow file j).version.map (·.2) = some (Short.ascii "V") := by
  have : (Short.tables file).any (fun t => (t (Short.ascii "f")).any fun j => (Short.nameRow file j).place != 0 && (Short.nameRow file j).version.map (·.2) == some (Short.ascii "V")) = true := by decide_cbv
  obtain ⟨t,mt,ok⟩ := List.any_eq_true.mp this
  obtain ⟨j,mj,ok⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  exact ⟨t,mt,j,mj,ok⟩

end SystemExport
