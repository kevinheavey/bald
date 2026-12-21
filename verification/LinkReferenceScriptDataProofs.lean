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

theorem encoded {machine flags fs b} (ok : encode machine flags fs = .ok b)
    {i f} (atSlot : fs[i]? = some f) :
    number b (64+8*i) f.width = f.value % (256^f.width) := by
  obtain ⟨_,_,next⟩ := bind_read ok
  dsimp only at next
  split at next <;> try contradiction
  rename_i obj packed
  cases next
  have m := List.mk_mem_indexed_iff_getElem?.mpr atSlot
  apply (Cell.pack_correct packed).2 (Field.cell (i,f))
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))

theorem materialized {machine flags opt external} {base result : α}
    {append : ByteArray → ResultOf α} {observe : α → ResultOf Job}
    (ok : materialize machine flags opt external base append observe = .ok result)
    {src cs} (script : opt.script = some src) (parsed : Script.script src = some cs)
    (data : ScriptWords.words cs ≠ []) :
    ∃ initial slots fs obj final, observe base = .ok initial ∧
      fields (initial.parts.map Part.scriptInput) cs.indexed = .ok slots ∧
      encode machine flags fs = .ok obj ∧ append obj = .ok result ∧ observe result = .ok final ∧
      contents final external slots = .ok fs ∧ ∀ f ∈ fs, Represents final f := by
  simp only [materialize,script,parsed,List.isEmpty_iff,ite_eq_right data] at ok
  obtain ⟨j,observed,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨slots,claimed,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨fs,_,ok⟩ := bind_read ok
  obtain ⟨obj,made,ok⟩ := bind_read ok
  obtain ⟨last,added,ok⟩ := bind_read ok
  obtain ⟨final,placed,ok⟩ := bind_read ok
  obtain ⟨actual,read,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  obtain ⟨_,valid,ok⟩ := bind_read ok
  cases ok
  have eq : actual = fs := of_decide_eq_true (checked same)
  rw [eq] at read
  exact ⟨j,slots,fs,obj,final,observed,claimed,made,added,placed,read,of_decide_eq_true (checked valid)⟩

theorem loaded_word {r j l b f} (ok : LinkReference.prepare r = .ok j)
    (file : Implements j l b) (raw : Represents j f) :
    ∃ p ∈ j.parts, p.name = f.name ∧ p.size = f.width ∧
      memory b (atId l p.block.id).address f.width = (Relr.octets f.width f.value).map some := by
  obtain ⟨p,m,name,size,_,_,sitesEq⟩ := raw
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

end LinkReference.ScriptData
