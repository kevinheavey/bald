import LinkReferenceBytes

/-! Relocation stores compose on whole section buffers. After any
sequence of successful writes, each touched byte is the loaded byte.
Each untouched byte retains its original value. -/
namespace LinkReference
open LinkPlan LinkObjects LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping
set_option maxRecDepth 4096

def Replays (out : ByteArray) (base : Nat) (rs : List Site) (src dst : List Nat) : Prop :=
  dst.length = src.length ∧
    ∀ i < src.length, dst[i]? = if rs.any (fun a => coversByte a i) then
      loadedByte (segments out) (bytes out) (base + i) else src[i]?

namespace Replays

variable {j : Job} {l : Layout} {out : ByteArray} {base : Nat} {a : Site}
variable {rs : List Site} {src mid dst : List Nat}

theorem empty (out : ByteArray) (base : Nat) (src : List Nat) :
    Replays out base [] src src := by
  simp [Replays]

theorem cons (one : Replays out base [a] src mid) (more : Replays out base rs mid dst) :
    Replays out base (a :: rs) src dst := by
  refine ⟨more.1.trans one.1,?_⟩
  intro i hi
  rw [more.2 i (by rwa [one.1]),one.2 i hi]
  cases t : coversByte a i <;> cases r : rs.any (fun x => coversByte x i) <;> simp [t,r]

private theorem range_write {i off : Nat} {xs : List Nat}
    (room : off + xs.length ≤ src.length) (edit : dst = src.take off ++ xs ++ src.drop (off + xs.length)) :
    dst.length = src.length ∧
      dst[i]? = if off ≤ i ∧ i < off + xs.length then xs[i-off]? else src[i]? := by
  have len : (src.take off).length = off := by rw [List.length_take]; omega
  have after : (src.take off ++ xs).length = off + xs.length := by simp [len]
  rw [edit]
  refine ⟨by rw [List.length_append,after,List.length_drop]; omega,?_⟩
  by_cases left : i < off
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt left,ite_eq_right (by omega)]
  by_cases right : i < off + xs.length
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),len,
      ite_eq_left (by omega)]
  · rw [List.getElem?_append_right (by omega),after,List.getElem?_drop,
      Nat.add_sub_of_le (by omega),ite_eq_right (by omega)]

theorem store (file : Implements j l out) (scope : Supported j)
    (live : a ∈ sites j.source (oracle j.source.input))
    (room : a.offset + (place l (oracle j.source.input) a).write.bytes.length ≤ src.length)
    (edit : dst = src.take a.offset ++ (place l (oracle j.source.input) a).write.bytes ++
      src.drop (a.offset + (place l (oracle j.source.input) a).write.bytes.length)) :
    Replays out (atId l a.owner).address [a] src dst := by
  refine ⟨(range_write (i := 0) room edit).1,?_⟩
  intro i _
  rw [(range_write (i := i) room edit).2]
  have width : (place l (oracle j.source.input) a).width = a.kind.form.width := rfl
  simp only [Field.length,width,List.any_cons,List.any_nil,Bool.or_false,coversByte,decide_eq_true_eq]
  split
  · rename_i h
    obtain ⟨v,read,write⟩ := fieldByte file scope live (i := i) (decide_eq_true h)
    exact write.trans read.symm
  · rfl

/-- Uncovered bytes are the input bytes. Every covered byte comes
from a successful store. Together these determine the entire slice. -/
theorem complete {b : ByteArray} {sec : Section} (size : src.length = sec.size)
    (copy : ∀ i < sec.size, src[i]? = some (bytes b (sec.start+i)))
    (uncovered : ∀ i < sec.size, rs.find? (fun a => coversByte a i) = none →
      loadedByte (segments out) (bytes out) (base+i) = some (bytes b (sec.start+i)))
    (done : Replays out base rs src dst) : dst.map some = memory out base sec.size := by
  have len := done.1.trans size
  apply List.ext_getElem (by simp [memory,len])
  intro i hi _
  have within : i < sec.size := by simpa [len] using hi
  have post := done.2 i (by rwa [size])
  rw [List.getElem?_eq_getElem (by omega)] at post
  simp only [memory,List.getElem_map,List.getElem_range]
  rw [post]
  split
  · rfl
  · rename_i miss
    rw [copy i within,uncovered i within]
    apply List.find?_eq_none.mpr
    exact fun a m hit => miss (List.any_eq_true.mpr ⟨a,m,hit⟩)

end Replays
end LinkReference
