import SystemLinkTlsAccess
import DynDtvRuntime

/-! The first use of a thread-local variable by a thread. Neither the loader nor `__tls_get_addr` has made the block
of its module yet. Code can ask for the address in two ways, with a pair in the GOT or with a descriptor, and both
lead to the same block. The loader is free to choose the number of the module, its generation and the block. -/
namespace SystemLink.Thread
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Call Cell)

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader}

/-- An access by the pair and one by a descriptor, for the variable that `g` reads from the file. -/
structure Both (x : Image) (v : View) (f h : Image.Field) (g : Dtv.Group) : Prop where
  pair : Access x v f .general
  descriptor : Access x v h .descriptor
  same : x.fieldKey f = x.fieldKey h
  /-- The symbol table has the name of the variable. -/
  named : (x.wantedSymbol (x.fieldKey f)).name = g.ref.name
  first : ∀ n, (Slot.general,x.fieldKey f,n) ∈ x.plan.slots → x.word n = g.site
  second : ∀ n, (Slot.descriptor,x.fieldKey f,n) ∈ x.plan.slots → x.word n = g.site+16

variable {f h : Image.Field} {g : Dtv.Group} {bias id entry arg gen : Nat} {cs : List Cell} {src : Relr.Store.File} {w u : Dtv.World}

/-- The operands of both instructions lead to the words that the call reads. -/
theorem Both.reach (k : Linked x b v) (both : Both x v f h g) (history : List Call) (small : l.bias+g.site+16 < 2^64) :
    let p := Dtv.RuntimePlan.lower g l.bias id entry arg gen
    Thread.reach (v.memory b l history) (l.bias+f.addr) = p.site ∧ Thread.reach (v.memory b l history) (l.bias+h.addr) = p.site+16 := by
  obtain ⟨n,one,eq⟩ := access_entry (l := l) k both.pair history
  obtain ⟨m,two,eq'⟩ := access_entry (l := l) k both.descriptor history
  rw [show Plan.slotKey .general (x.fieldKey f) = x.fieldKey f from rfl] at one
  rw [show Plan.slotKey .descriptor (x.fieldKey h) = x.fieldKey h from rfl,← both.same] at two
  rw [eq,eq',both.first n one,both.second m two]
  simp only [Dtv.RuntimePlan.lower]
  omega

/-- Each call that succeeds leaves the thread with the module's current block, and returns the variable's address in it.
This covers a call that makes the block and one that finds it. -/
theorem dynamic_address (safe : Runtime.valid cs)
    (included : (Dtv.RuntimePlan.lower g bias id entry arg gen).cells ⊆ cs) (fit : (Dtv.RuntimePlan.lower g bias id entry arg gen).bounded)
    (history : List Call) (ok : Dtv.Reachable w) {m : Dtv.Image} (live : w.live id = some m) (now : m.generation = gen)
    (e : Dtv.RuntimePlan.Demand) (width : e.tp < 2^64)
    (step : (Dtv.RuntimePlan.lower g bias id entry arg gen).service (Runtime.loaded src cs history) w e = some u) :
    (Dtv.RuntimePlan.lower g bias id entry arg gen).Published (Runtime.loaded src cs history) ∧
    ∃ block, Dtv.visible u e.tp id = some block ∧ block.generation = gen ∧ g.off < block.data.length ∧
      Dtv.gd block g.off = block.base+g.off ∧ Dtv.desc block e.tp g.off = block.base+g.off :=
  ⟨Dtv.RuntimePlan.physical safe included fit src history,
    Dtv.RuntimePlan.resolved_call safe included fit history ok live now e width step⟩

/-- The first call of a thread always succeeds. Its block starts with the bytes that the library's file has now, and with
zeros after them, even if another library had this module number before. -/
theorem first_dynamic (addend : g.addend = 0) {file : ByteArray} {segment : Relr.Mapping.Segment} {align : Nat}
    (extent : segment.filesz ≤ segment.memsz) (inside : g.sym.value < segment.memsz)
    (safe : Runtime.valid cs)
    (included : (Dtv.RuntimePlan.lower g bias id entry arg gen).cells ⊆ cs) (fit : (Dtv.RuntimePlan.lower g bias id entry arg gen).bounded)
    (history : List Call) (ok : Dtv.Reachable w) (live : w.live id = some ⟨gen,align,Tls.template file segment⟩)
    (e : Dtv.RuntimePlan.Demand) (width : e.tp < 2^64) (miss : Dtv.visible w e.tp id = none)
    (place : Dtv.fits ⟨gen,align,Tls.template file segment⟩ e.base) :
    let off := g.sym.value
    ∃ u block, (Dtv.RuntimePlan.lower g bias id entry arg gen).service (Runtime.loaded src cs history) w e = some u ∧
      Dtv.visible u e.tp id = some block ∧ Dtv.gd block off = e.base+off ∧ Dtv.desc block e.tp off = e.base+off ∧
      block.data[off]? = some (if off < segment.filesz then bytes file (segment.offset+off) else 0) := by
  intro off
  have len := Tls.template_size (b := file) extent
  have fits : g.sym.value < 2^64 := by
    have bound : e.base+(Tls.template file segment).length ≤ 2^64 := place.2.2.2
    omega
  have offset : (Dtv.RuntimePlan.lower g bias id entry arg gen).offset = g.sym.value := by
    simp [Dtv.RuntimePlan.lower,Dtv.Group.off,addend,Tls.dtpoff,Nat.mod_eq_of_lt fits]
  obtain ⟨u,block,step,_,_,seen,data,gd,desc⟩ := Dtv.RuntimePlan.first_use (p := Dtv.RuntimePlan.lower g bias id entry arg gen)
    (history := []) (w := w) safe included fit history ok live rfl rfl e (by simp) miss width (by rwa [offset,len]) place
  refine ⟨u,block,step,seen,?_,?_,?_⟩
  · rwa [offset] at gd
  · rwa [offset] at desc
  · rw [data]
    exact Tls.template_exact _ _ _ inside

end SystemLink.Thread
