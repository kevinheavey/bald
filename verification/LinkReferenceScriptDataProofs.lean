import LinkReferenceScriptData
import LinkReferenceBytes

/-! Relate captures to the standalone script evaluator and the private
object's data to each byte loaded in a validated executable. -/
namespace LinkReference.ScriptData
open LinkObjects LinkPlan Relr.Dynamic Relr.Elf Packing
set_option maxRecDepth 4096

theorem capture {e next : Script.Env} {name : String} {t : Script.Tree} {width : Nat}
    (privateName : name.startsWith ScriptWords.tag)
    (ok : ScriptWords.assign e name t = some next) (w : Script.Work) (env : w.env = e) :
    ∃ v k, next.symbols.lookup name = some (v,k) ∧ next.dot = e.dot ∧
      Script.act [] w (.bytes width t) = some (Script.push w (Relr.octets width v)) := by
  unfold ScriptWords.assign at ok
  rw [ite_eq_left privateName] at ok
  obtain ⟨⟨v,k⟩,value,ok⟩ := Script.bind_ok.mp ok
  cases ok
  refine ⟨v,k,by simp,rfl,?_⟩
  simp [Script.act,env,value]

theorem encoded {machine flags props fs b} (ok : encode machine flags props fs = .ok b)
    {i f} (atSlot : fs[i]? = some f) (data : f.nobits = false) :
    number b (64+8*i) f.width = f.value % (256^f.width) := by
  obtain ⟨_,_,next⟩ := bind_read ok
  dsimp only at next
  split at next <;> try contradiction
  rename_i obj packed
  cases next
  have m := List.mk_mem_indexed_iff_getElem?.mpr atSlot
  have read := (Cell.pack_correct packed).2 (Field.cell (i,f))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))
  simpa [Field.cell,data] using read

theorem materialized {machine flags opt external} {base result : α}
    {append : ByteArray → ResultOf α} {observe survey inspect : α → ResultOf Job}
    (ok : materialize machine flags opt external base append observe survey inspect = .ok result)
    {src cs} (script : opt.script = some src) (parsed : Script.script src = some cs)
    (active : ScriptWords.words cs ≠ [] ∨ result ≠ base) :
    ∃ initial slots fs obj final, inspect base = .ok initial ∧
      fields (initial.parts.map Part.scriptInput)
        (ScriptOrphans.extend (opt.fileRules initial.source.input cs) (initial.parts.map Part.scriptInput)).indexed =
          .ok slots ∧
      encode machine flags initial.propertyRows fs = .ok obj ∧ append obj = .ok result ∧ observe result = .ok final ∧
      final.propertyRows = initial.propertyRows ∧ contents final external slots = .ok fs ∧ ∀ f ∈ fs, Represents final f := by
  have skip (no : (ScriptWords.words cs).isEmpty) (eq : Except.ok (ε := String) base = .ok result) :
      False := by
    cases eq
    exact (active.resolve_right (by simp)) (List.isEmpty_iff.mp no)
  simp only [materialize,script,parsed] at ok
  split at ok
  · rename_i no
    exact (skip ((Bool.and_eq_true ..).mp no).1 ok).elim
  obtain ⟨j,observed,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨slots,claimed,ok⟩ := bind_read ok
  split at ok
  · rename_i no
    exact (skip ((Bool.and_eq_true ..).mp no).1 ok).elim
  obtain ⟨fs,_,ok⟩ := bind_read ok
  obtain ⟨obj,made,ok⟩ := bind_read ok
  obtain ⟨last,added,ok⟩ := bind_read ok
  obtain ⟨final,placed,ok⟩ := bind_read ok
  obtain ⟨_,props,ok⟩ := bind_read ok
  obtain ⟨actual,read,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  obtain ⟨_,valid,ok⟩ := bind_read ok
  cases ok
  have eq : actual = fs := of_decide_eq_true (checked same)
  rw [eq] at read
  exact ⟨j,slots,fs,obj,final,observed,claimed,made,added,placed,
    beq_iff_eq.mp (checked props),read,of_decide_eq_true (checked valid)⟩

theorem loaded_word {r j l b f} (ok : LinkReference.prepare r = .ok j)
    (file : Implements j l b) (raw : Represents j f) (data : f.nobits = false) :
    ∃ p ∈ j.parts, p.name = f.name ∧ p.size = f.width ∧
      memory b (atId l p.block.id).address f.width = (Relr.octets f.width f.value).map some := by
  obtain ⟨p,m,name,size,_,_,sitesEq⟩ := raw
  simp only [data,Bool.false_eq_true,ite_false] at sitesEq
  obtain ⟨_,_,blocks,_,_⟩ := prepared ok
  have kept := List.mem_map_of_mem (f := Part.block) m
  rw [blocks] at kept
  refine ⟨p,m,name,size,?_⟩
  have len : (Relr.octets f.width f.value).length = f.width :=
    Relr.Store.word_size f.width f.value false
  apply List.ext_getElem (by simp [memory,len])
  intro i _ hi
  have lt : i < (Relr.octets f.width f.value).length := by simpa using hi
  let v := (Relr.octets f.width f.value)[i]
  have small : v < 256 := Relr.validOctets _ _ v (List.getElem_mem lt)
  have modulo : ((v : Int) % 256).toNat % 256 = v := by omega
  have indexed : (i,v) ∈ (Relr.octets f.width f.value).indexed :=
    List.mk_mem_indexed_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  have site : byte p.block.id (i,v) ∈ sites j.source (oracle j.source.input) :=
    List.mem_flatMap.mpr ⟨p.block,kept,sitesEq.symm ▸ List.mem_map_of_mem indexed⟩
  have stored := (loaded file (supported ok) site).2
  simp only [memory,List.getElem_map,List.getElem_range]
  simpa [byte,LinkPlan.place,LinkLayout.Field.write,LinkLayout.Field.expression,
    LinkLayout.Field.base,LinkLayout.Field.width,LinkLayout.Kind.form,LinkLayout.Form.width,
    LinkLayout.Form.bits,Relr.FileHistory.word,Relr.order,Relr.octets,memory,modulo]
    using stored

/-- A script-only reservation is readable as zeros throughout and
does not map any file byte, including at its two endpoints. -/
theorem loaded_reservation {j l b machine f} (file : Implements j l b machine)
    (raw : Represents j f) (storage : f.nobits = true) :
    ∃ p ∈ j.parts, p.name = f.name ∧ p.size = f.width ∧
      ∀ i < f.width,
        let a := (atId l p.block.id).address + i
        Relr.Mapping.offsetOf (segments b) a = none ∧
        Relr.Mapping.loadedByte (segments b) (bytes b) a = some 0 := by
  obtain ⟨p,m,name,size,zero,_,_⟩ := raw
  exact ⟨p,m,name,size,fun _ hi => zero_loaded file m (zero.trans storage) (size.symm ▸ hi)⟩

end LinkReference.ScriptData
