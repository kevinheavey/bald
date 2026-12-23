import LinkReferenceDynamicTlsRuntimeProofs

/-! Read a private IE word or the pair of words in a descriptor. Its
module is selected by ID, even if a preloaded object exports the same
name. DTP-relative operands remain in the caller's code. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record Config Call word)
open Relr.Dynamic.Tls (Block Module dtpoff tpoff layout)
open Relr.Store (File read)
open TlsUse.Runtime (lower readAddress fetched descriptor)

variable {x : Image} {b : ByteArray} {u : StaticAccess} {cfg : Config}

private theorem found {ms : List Module} {m : Module}
    (unique : (ms.map (·.id)).Nodup) (live : m ∈ ms) :
    ms.find? (·.id == m.id) = some m := by
  induction ms with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp live with rfl | ht
    · simp
    have ne : (y.id == m.id) = false := beq_eq_false_iff_ne.mpr fun eq =>
      miss (List.mem_map.mpr ⟨m,ht,eq.symm⟩)
    simp only [List.find?_cons,ne]
    exact ih nd ht

def StaticKey.model (k : StaticKey) : TlsUse.Model :=
  if k.form == .ie then .ie else .desc

theorem staticWords {ms : List Module} {o : Relr.Dynamic.Mixed.Image} {rs : List Record}
    {cs : List Relr.Dynamic.Runtime.Cell} {other : Record → Relr.Dynamic.Runtime.Action}
    {m : Module} (compiled : rs.mapM (lower ms o cfg m.id other) = .ok cs)
    (safe : Relr.Dynamic.Runtime.valid cs) (src : File) (history : List Call)
    (unique : (ms.map (·.id)).Nodup) (member : m ∈ ms)
    {q v : Nat} {k : StaticKey} {plt : Bool} (row : Record.mk q k.kind 0 v plt ∈ rs)
    (bound : cfg.descriptor < 2^64) {bs : List Block} {w : Block}
    (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs) (delta : m.delta = w.delta) (inside : v < w.init.length) :
    readAddress k.model (Relr.Dynamic.Runtime.loaded src cs history) q bs w.tp cfg.descriptor =
      some (w.base+v) := by
  have fit : v < 2^64 := by
    simp only [Relr.Dynamic.Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨_,_,_,_,_⟩ := (ok.2 w live).1
    omega
  have off : dtpoff 0 v = v := by simp [dtpoff,Nat.mod_eq_of_lt fit]
  have ⟨_,ie,desc⟩ := Relr.Dynamic.Tls.addresses ok live cfg.descriptor 0 v (by rwa [off])
  rw [off] at ie desc
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all compiled _ row
  let r := Record.mk q k.kind 0 v plt
  let data := Relr.Dynamic.Runtime.Group.encoding cfg w r 0
  have step : lower ms o cfg m.id other r = .ok ⟨q,.data data⟩ := by
    by_cases h : k.form == .ie <;>
      simp [lower,r,StaticKey.kind,h,found unique member,data,Relr.Dynamic.Runtime.Group.encoding,tpoff,delta] <;> rfl
  rw [step] at eq
  cases eq
  have stored := Relr.Dynamic.Runtime.effect safe src history _ hc
  change read (Relr.Dynamic.Runtime.loaded src cs history) q data.length = data at stored
  have small : tpoff w 0 v < 2^64 := Nat.mod_lt _ (by decide)
  by_cases h : k.form == .ie
  · simp [data,Relr.Dynamic.Runtime.Group.encoding,r,StaticKey.kind,h] at stored
    simp only [StaticKey.model,h,ite_true,readAddress,fetched stored small,ie]
  · simp [data,Relr.Dynamic.Runtime.Group.encoding,r,StaticKey.kind,h] at stored
    simp only [StaticKey.model,h,readAddress,descriptor stored bound small]
    exact desc

end LinkReference.Dynamic.TlsLocal
