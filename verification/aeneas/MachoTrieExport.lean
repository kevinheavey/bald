import MachoTrieLayout
import MachoLinkTablesExport

/-! What a name is exported as, and the nodes that a patch appends. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (uleb file nameBytes offset)
open MachoLink.Tables.Trie (leafBytes exportBytes exportFlags nameThere)
open MachoOctets (octet octets step)
open MachoTrieWrite MachoTrieNodes MachoTrieSizes
open bald_macho_trie_node (Terminal)
namespace MachoTrieExport
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Buffer := alloc.vec.Vec Std.U8

theorem export_flags (kind : Std.U64) (weak reexport : Bool) (known : kind.val < 4) :
    ∃ f, bald_macho_trie_node.export_flags kind weak reexport = ok f ∧
      f.val = exportFlags kind.val weak (if reexport then 1 else 0) := by
  have run : bald_macho_trie_node.export_flags kind weak reexport =
      ok ((kind ||| (if weak then 4#u64 else 0#u64)) ||| (if reexport then 8#u64 else 0#u64)) := by
    unfold bald_macho_trie_node.export_flags
    cases weak <;> cases reexport <;>
      simp [bald_macho_trie_node.bald_macho_types.EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION,
        bald_macho_trie_node.bald_macho_types.EXPORT_SYMBOL_FLAGS_REEXPORT,lift]
  refine ⟨_,run,?_⟩
  have cases_ : kind.val = 0 ∨ kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 := by omega
  rcases cases_ with h | h | h | h <;> cases weak <;> cases reexport <;> simp [h,exportFlags]

/-- What the reference exports for a terminal: an offset in the image, an absolute value or another library's name. -/
def target (base : Nat) (kind : Nat) (t : Terminal) (there : String) : MachoLink.ExportTarget :=
  match t.reexport, kind with
  | some _, _ => .reexport (t.value.val - 1) there
  | none, 0 => .regular (base + t.value.val)
  | none, 1 => .threadLocal (base + t.value.val)
  | none, _ => .absolute t.value.val

/-- A terminal's bytes are the reference's for the same export. -/
theorem payload_exports {base : Nat} {kind : Nat} {weak : Bool} {t : Terminal} {here there : String}
    (known : kind < 3) (flags : t.flags.val = exportFlags kind weak (if t.reexport.isSome then 1 else 0))
    (fits : t.reexport = none → base + t.value.val < 2 ^ 64)
    (other : ∀ l, t.reexport = some l → kind = 0 ∧ 0 < t.value.val ∧ nameThere here there = .ok (octets l.val)) :
    exportBytes base ⟨here,target base kind t there,weak⟩ = .ok (payload t) := by
  have small := t.value.hBounds
  have small : t.value.val < 2 ^ 64 := small
  rcases t with ⟨f,v,_ | l⟩
  · have fits := fits rfl
    simp only at fits small
    have off : offset base (base + v.val) = .ok v.val := by
      simp only [offset,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok]
      exact ⟨(),by simpa using fits,by omega⟩
    simp only [payload,flags,Option.isSome_none,Bool.false_eq_true,ite_false]
    have cases_ : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
    rcases cases_ with rfl | rfl | rfl
    · simp only [exportBytes,target,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
      exact ⟨_,off,by simp⟩
    · simp only [exportBytes,target,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
      exact ⟨_,off,by simp⟩
    · simp only [exportBytes,target,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok]
      exact ⟨(),by simpa using small,by simp⟩
  · obtain ⟨rfl,pos,text⟩ := other l rfl
    simp only at pos small
    have back : v.val - 1 + 1 = v.val := by omega
    simp only [payload,flags,Option.isSome_some,ite_true]
    simp only [exportBytes,target,back,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok]
    exact ⟨(),by simpa using small,_,text,rfl⟩

/-- A whole buffer that a writer filled from `p` on. -/
theorem Wrote.filled {a b : List Std.U8} {p q : Nat} {l : List UInt8} (h : Wrote a b p q l) (full : q = a.length) :
    octets b = (octets a).take p ++ l := by
  rw [h.is,List.drop_eq_nil_of_le (by simp [full]),List.append_nil]

theorem terminal_bytes (flags value : Std.U64) {r : Buffer} (run : bald_macho_trie_node.terminal_bytes flags value = ok r) :
    octets r.val = payload ⟨flags,value,none⟩ := by
  obtain ⟨a,a1,a2⟩ := uleb_size flags
  obtain ⟨b,b1,b2⟩ := uleb_size value
  have sa := (MachoLink.Tables.spare_fits flags.hBounds).2
  have sb := (MachoLink.Tables.spare_fits value.hBounds).2
  have big : 20 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨c,c1,c2,c3⟩ := sum_fits (x := a) (y := b) rfl
    (by rw [a2,b2]; simp only [uleb,CoreLink.padded_length]; omega)
  obtain ⟨v,v1,v2,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 c rfl)
  unfold bald_macho_trie_node.terminal_bytes at run
  simp only [a1,b1,c2,c3,v1,bind_ok,lift,alloc.vec.Vec.deref_mut,uncurry_apply_pair] at run
  obtain ⟨⟨p,s⟩,h1,run⟩ := step run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨q,s2⟩,h2,run⟩ := step run
  obtain rfl : _ = r := by simpa using run
  have w := (put_uleb h1).trans (put_uleb h2)
  have stop := w.stop
  have len : v.slice.val.length = a.val + b.val := by
    change v.val.length = _
    rw [v2,List.length_replicate,c1]
  have := Wrote.filled w (by rw [stop,len,a2,b2]; simp)
  change octets s2.val = _
  simpa [payload] using this

/-- `append_node` appends the node, if it has at most 255 nodes below. -/
theorem append_node {out r : Buffer} {t : Slice Std.U8} {edges : Slice Edge} {ps : Slice Std.Usize} {wide done : Bool}
    (real : ∀ e ∈ edges.val, e.2.val < ps.val.length)
    (fit : out.val.length + (bytes wide (some (octets t.val)) (placed ps.val edges.val)).length ≤ Std.Usize.max)
    (run : bald_macho_trie_node.append_node out t edges ps wide = ok (done,r)) :
    if edges.val.length ≤ 255 then
      done = true ∧ octets r.val = octets out.val ++ bytes wide (some (octets t.val)) (placed ps.val edges.val)
    else done = false ∧ r = out := by
  unfold bald_macho_trie_node.append_node at run
  by_cases few : edges.val.length ≤ 255
  · rw [ite_eq_left few]
    simp only at run
    rw [ite_eq_right (by simp; exact few)] at run
    simp only [bytes,leafBytes,List.length_append,List.length_singleton,labels_length,List.length_map] at fit
    have below : ∃ z, (if wide then (5#usize * edges.len) else bald_macho_trie_node.positions_size edges ps) = ok z ∧
        (if wide then lift (Std.Usize.wrapping_mul 5#usize edges.len) else bald_macho_trie_node.positions_size edges ps) = ok z ∧
        z.val = (edges.val.map fun e => (place wide (spot ps.val e.2.val)).length).sum := by
      cases wide
      · simp only [Bool.false_eq_true,ite_false,and_self_left] at fit ⊢
        have : (edges.val.map fun e => (place false (spot ps.val e.2.val)).length) =
          edges.val.map fun e => (uleb (spot ps.val e.2.val)).length := by simp [place]
        rw [this] at fit ⊢
        exact positions_size real (by omega)
      · simp only [ite_true,wide_length] at fit ⊢
        obtain ⟨z,z1,z2⟩ := Straight.result (Std.Usize.mul_spec (x := 5#usize) (y := edges.len) (by simp; omega))
        refine ⟨z,z1,?_,by simpa using z2⟩
        rw [lift,ok.injEq]
        apply UScalar.eq_of_val_eq
        rw [Std.Usize.wrapping_mul_val_eq,z2]
        apply Nat.mod_eq_of_lt
        rw [← z2,UScalar.size_def]; exact z.hBounds
    obtain ⟨z,z1,z2,z3⟩ := below
    obtain ⟨u,u1,u2⟩ := uleb_size (UScalar.cast .U64 t.len)
    rw [wide64] at u2
    obtain ⟨l,l1,l2⟩ := labels_size (edges := edges) (by omega)
    have tl : t.len.val = t.val.length := by simp
    rw [tl] at u2
    obtain ⟨a,a1,a2,a3⟩ := sum_fits (x := u) (y := t.len) rfl (by omega)
    obtain ⟨b,b1,b2,b3⟩ := sum_fits (x := a) (y := l) rfl (by omega)
    obtain ⟨c,c1,c2,c3⟩ := sum_fits (x := b) (y := z) rfl (by omega)
    have ol : (alloc.vec.Vec.len out).val = out.val.length := by simp
    obtain ⟨d,d1,d2,d3⟩ := sum_fits (x := alloc.vec.Vec.len out) (y := c) rfl (by omega)
    obtain ⟨v,v1,v2⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 out d 0#u8 rfl)
    have run : (do
        let (_,s1) ← bald_macho_trie_node.put_encoded v.slice (alloc.vec.Vec.len out) t edges ps wide
        ok (true,({slice := s1} : Buffer))) = ok (done,r) := by
      cases wide <;> simp only [Bool.false_eq_true,ite_true,ite_false,lift] at z1 z2 run ⊢ <;>
        simpa only [z1,z2,bind_ok,u1,a2,a3,l1,b2,b3,c2,c3,d2,d3,v1,alloc.vec.Vec.deref_mut,uncurry_apply_pair] using run
    obtain ⟨⟨q,s1⟩,h1,run⟩ := step run
    obtain ⟨rfl,rfl⟩ : true = done ∧ _ = r := by simpa using run
    have w := put_encoded h1
    have stop := w.stop
    simp only [bytes,leafBytes,List.length_append,List.length_singleton,labels_length,List.length_map] at stop
    have grown : v.val = out.val ++ List.replicate c.val 0#u8 := by
      rw [v2,List.resize,d1,ol,List.take_of_length_le (by omega)]
      simp
    have len : v.slice.val.length = out.val.length + c.val := by
      change v.val.length = _
      rw [grown]; simp
    refine ⟨rfl,?_⟩
    change octets s1.val = _
    rw [Wrote.filled w (by rw [len]; omega),ol]
    change (octets v.val).take _ ++ _ = _
    rw [grown]
    simp [octets]
  · rw [ite_eq_right few]
    simp only at run
    rw [ite_eq_left (by simp; omega)] at run
    simpa [eq_comm] using run

#print axioms export_flags
#print axioms payload_exports
#print axioms terminal_bytes
#print axioms append_node

end MachoTrieExport
