import CoreLinkCodec

/-! Values with a count or size before them, as WebAssembly writes lists,
names and sections. `CoreLinkCodec` has the general part. -/
namespace CoreLink
namespace Codec

abbrev u32 := unsigned 32

/-- A count and that many values. -/
def vec (c : Codec α) : Codec (Array α) where
  put vs := putUnsigned vs.size ++ putAll c.put vs.toList
  get := do c.get.many (← u32.get) #[]
  ok vs := vs.size < 2^32 && vs.all c.ok
  exact vs h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
    refine (reads_unsigned 32 vs.size h.1).bind ?_
    simpa using reads_many c vs.toList (fun v m => h.2 v (by simpa using m)) #[]

def list (c : Codec α) : Codec (List α) := c.vec.map Array.toList List.toArray (by simp)

/-- A size and that many bytes. -/
def blob : Codec ByteArray where
  put b := putUnsigned b.size ++ b
  get := do Get.bytes (← u32.get)
  ok b := b.size < 2^32
  exact b h := (reads_unsigned 32 b.size (by simpa using h)).bind (.bytes b)

end Codec

/-- A block with its size before it. -/
def Block.sized (c : Block α) : Codec α where
  put v := Codec.blob.put (c.put v)
  get := do
    let b ← Codec.blob.get
    fun _ p => match c.get b with
      | .ok v => .ok (v, p)
      | .error e => .error s!"{e} of the part ending at {p}"
  ok v := c.ok v && Codec.blob.ok (c.put v)
  exact v h := by
    simp only [Bool.and_eq_true] at h
    refine (Codec.blob.exact _ h.2).bind' ?_
    intro b p _
    simp [c.exact v h.1]

/-- A name, as its bytes. -/
def Codec.name : Codec String where
  put s := blob.put (plain s)
  get := do return spell (← blob.get)
  ok s := blob.ok (plain s) && (letters s).all (· < 256)
  exact s h := by
    simp only [Bool.and_eq_true] at h
    exact (blob.exact _ h.1).bind' (by simpa [spell_plain s h.2] using Reads.pure s)

end CoreLink
