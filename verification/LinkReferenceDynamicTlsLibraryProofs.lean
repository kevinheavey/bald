import LinkReferenceDynamicTlsLibrary

/-! A mixed provider supplies code, data and TLS offsets.
Every byte of an advertised TLS object fits the actual template. A
function import denotes code mapped with execute permission. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Mapping Relr.Dynamic.Tls
open Relr.Dynamic (DynSym Source)
open Relr.Dynamic.Runtime (Record)

theorem imageSource {s : Source} {o : Public.ObjectImage}
    (ok : Relr.Dynamic.Mixed.image s = .ok o) : o.src = s := by
  unfold Relr.Dynamic.Mixed.image at ok
  obtain ⟨_,_,ok⟩ := Relr.Dynamic.Dir.bound ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Relr.Dynamic.Dir.bound ok
  repeat' first | contradiction | split at ok
  all_goals exact congrArg Relr.Dynamic.Mixed.Image.src (Except.ok.inj ok).symm

namespace Dso

variable {b : ByteArray} {id delta : Nat} {d : DynSym} {imp : Import}

/-- The runtime alignment and module ID are arguments to the reader,
including when the loader used different values from the link plan. -/
theorem reopened {m : Module} (h : Provides m) :
    provider m.file m.id m.delta = .ok m ∨
    ∃ c : Certificate m.file m.id m.delta, (supply c).mod = m := by
  unfold Provides read at h
  split at h
  · rename_i eq
    exact Or.inl (eq.trans (congrArg Except.ok (Option.some.inj h)))
  · cases q : inspect m.file m.id m.delta with
    | error e => rw [q] at h; contradiction
    | ok c =>
      rw [q] at h
      exact Or.inr ⟨c,Option.some.inj h⟩

theorem sized (c : Certificate b id delta) (mem : d ∈ c.obj.raw)
    (defined : d.shndx ≠ 0) :
    ∃ i, c.obj.raw[i]? = some d ∧ Exported c.obj i d ∧
      ∃ a p, c.obj.dir.ts.lookup 6 = some a ∧
        mapRange c.obj.dir.ss b.size a (c.obj.raw.length*24) = some p ∧
        d.value = number b (p+i*24+8) 8 ∧ c.obj.size i = number b (p+i*24+16) 8 := by
  obtain ⟨i,di⟩ := List.mem_iff_getElem?.mp mem
  have row := c.valid.2.2.2.1 (i,d) (List.mk_mem_indexed_iff_getElem?.mpr di)
  rcases row with ⟨_,zero⟩ | ⟨eq,_⟩ | good
  · exact False.elim (defined zero)
  · exact False.elim (defined eq)
  obtain ⟨a,p,ha,hp,physical⟩ := Relr.Dynamic.Mixed.size_physical c.obj
  obtain ⟨q,hq,val,len⟩ := physical i (List.getElem?_eq_some_iff.mp di).choose
  rw [di] at hq
  cases hq
  have src : c.obj.src.bytes = b := congrArg (·.bytes) (imageSource c.decoded)
  rw [src] at hp val len
  exact ⟨i,di,good,a,p,ha,hp,val,len⟩

/-- Physical dynamic symbol size bounds the entire initial value, including
an initialized prefix and an arbitrary number of zero-filled bytes. -/
theorem storage (c : Certificate b id delta) (mem : d ∈ (supply c).mod.defs) :
    let m := (supply c).mod
    ∃ i, c.obj.raw[i]? = some d ∧ d.info = 0x16 ∧ c.obj.ver.entries[i]? = some none ∧
      0 < c.obj.size i ∧ d.value + c.obj.size i ≤ m.segment.memsz ∧
      ∀ k < c.obj.size i, ∀ tp bs, Relr.Dynamic.Tls.layout bs → m.block tp ∈ bs →
        ∀ f, initialMemory f bs ((m.block tp).base+(d.value+k)) =
          if d.value+k < m.segment.filesz then bytes b (m.segment.offset+(d.value+k)) else 0 := by
  intro m
  obtain ⟨raw,ok⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨i,di,⟨_,_,_,_,_,_,ver,sz,kind⟩,_⟩ := sized c raw ok.2
  rcases kind with ⟨tls,fit⟩ | ⟨func,_⟩ | ⟨data,_⟩
  · refine ⟨i,di,tls,ver,sz,fit,?_⟩
    intro k hk tp bs place live f
    have bound : d.value + k < m.segment.memsz :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) fit
    have value := template_exact b m.segment _ bound
    change (m.block tp).init[d.value+k]? = _ at value
    rw [← initialized place live f] at value
    obtain ⟨_,byte⟩ := List.getElem?_eq_some_iff.mp value
    rw [Relr.Store.read_at] at byte
    exact byte
  · rcases func with h|h <;> simp [h] at ok
  · rcases data with h|h <;> simp [h] at ok

/-- Ordinary lookup never treats a TLS offset as an address. Object
exports carry the dynamic size which bounds a later COPY source. -/
theorem ordinaryExport (c : Certificate b id delta) (mem : imp ∈ (supply c).ordinary) :
    ∃ i d, c.obj.raw[i]? = some d ∧ imp = ⟨d.name,d.info%16,c.obj.dir.soname,none⟩ ∧
      c.obj.ver.entries[i]? = some none ∧ 0 < c.obj.size i ∧
      (((d.info = 0x12 ∨ d.info = 0x22) ∧ Provider.executable c.obj d.value (c.obj.size i) = true) ∨
       ((d.info = 0x11 ∨ d.info = 0x21) ∧ Relr.Dynamic.Runtime.holds c.obj d.value (c.obj.size i) = true)) := by
  simp only [Supply.ordinary,supply,Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  obtain ⟨raw,ok⟩ := List.mem_filter.mp hd
  simp only [Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨i,di,⟨_,_,_,_,_,_,ver,sz,kind⟩,_⟩ := sized c raw ok.2
  refine ⟨i,d,di,rfl,ver,sz,?_⟩
  rcases kind with ⟨tls,_⟩ | other
  · simp [tls] at ok
  · exact other

theorem callable (c : Certificate b id delta) (mem : imp ∈ (supply c).ordinary)
    (fn : imp.kind = 2) :
    ∃ i d, c.obj.raw[i]? = some d ∧ imp = ⟨d.name,2,c.obj.dir.soname,none⟩ ∧
      (d.info = 0x12 ∨ d.info = 0x22) ∧ c.obj.ver.entries[i]? = some none ∧ 0 < c.obj.size i ∧
      Provider.executable c.obj d.value (c.obj.size i) = true := by
  obtain ⟨i,d,di,rfl,ver,sz,kind⟩ := ordinaryExport c mem
  change d.info%16 = 2 at fn
  rcases kind with ⟨func,code⟩ | ⟨data,_⟩
  · exact ⟨i,d,di,by rw [fn],func,ver,sz,code⟩
  · rcases data with h|h <;> simp [h] at fn

/-- Loader writes, including the descriptor's second word, cannot
change any byte copied from this module's initialization image. -/
theorem separate (c : Certificate b id delta) {r : Record} (mem : r ∈ c.rows)
    {k : Nat} (live : k < (supply c).mod.segment.filesz) :
    let p := (supply c).mod.segment.vaddr+k
    p < r.offset ∨ r.offset+width r ≤ p := by
  intro p
  have safe := (c.valid.2.2.2.2.2.2.1 r mem).2.1
  have le : width r ≤ extent r := by
    unfold extent width
    split <;> split <;> decide
  dsimp only [p,supply,Public.self] at live ⊢
  omega

/-- The non-relocated offset in a private GD/LD tuple is bounded by
this module's PT_TLS. Even a descriptor write from a different row
cannot reach the offset word. -/
theorem privateOffset (c : Certificate b id delta) {r : Record} (mem : r ∈ c.rows)
    (own : localTuple r = true) :
    peek 8 (Relr.Dynamic.memory c.obj.src c.obj.dir) (r.offset+8) < (supply c).mod.segment.memsz ∧
    ∀ t ∈ c.rows, t ≠ r → t.offset + width t ≤ r.offset ∨ r.offset+16 ≤ t.offset := by
  have ⟨rs,pairs⟩ := c.valid.2.2.2.2.2.2
  have ⟨kind,idx⟩ : r.kind = 16 ∧ r.index = 0 := by simpa [localTuple] using own
  constructor
  · rcases (rs r mem).2.2 with ⟨_,_,_,offset⟩ | ⟨_,_,kind'⟩ | ⟨eq,_⟩ | ⟨pos,_⟩
    · exact offset
    · rcases kind' with ⟨ie,_⟩ | desc <;> omega
    · omega
    · omega
  · intro t entry ne
    have all : c.rows.Pairwise (fun a b => a = b ∨
        a.offset + extent a ≤ b.offset ∨ b.offset + extent b ≤ a.offset) :=
      pairs.imp (fun h => Or.inr h)
    have disjoint := List.Pairwise.forall_of_forall_of_flip
      (R := fun (a b : Record) => a = b ∨
        a.offset + extent a ≤ b.offset ∨ b.offset + extent b ≤ a.offset)
      (fun _ _ => Or.inl rfl) all (all.imp fun h => h.imp Eq.symm Or.symm) entry mem
    have := disjoint.resolve_left ne
    have le : width t ≤ extent t := by
      unfold extent width
      split <;> split <;> decide
    have size : extent r = 16 := by simp [extent,own]
    omega

/-- An IE or TLSDESC row with symbol index zero names a byte of the
owner's own template, even when another DSO exports the same name. -/
theorem privateStatic (c : Certificate b id delta) {r : Record} (mem : r ∈ c.rows)
    (own : r.index = 0) (kind : r.kind = 18 ∨ r.kind = 36) :
    r.addend < (supply c).mod.segment.memsz ∧
    (r.kind = 18 → r.plt = false ∧ ((c.obj.dir.ts.lookup 30).getD 0).testBit 4 = true) := by
  obtain ⟨table,_,h⟩ := c.valid.2.2.2.2.2.2.1 r mem
  rcases h with ⟨ld,_⟩ | ⟨_,offset,form⟩ | ⟨rel,_⟩ | ⟨pos,_⟩
  · have : r.kind = 16 := (show r.kind = 16 ∧ r.index = 0 by simpa [localTuple] using ld).1
    omega
  · refine ⟨offset,fun ie => ⟨by rcases table with h|h|h <;> first | exact h | omega,?_⟩⟩
    exact (form.resolve_right (by omega)).2
  · omega
  · omega

end Dso
end LinkReference.Dynamic.TlsUse
