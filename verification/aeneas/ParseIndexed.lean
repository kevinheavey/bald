import ParseReads

/-! The rows that Bald prepares for binding names agree with the names that the
reference reads, for a file that it parses without help. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs)
open bald_elf_abi (Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- `c_str_hash2` finds the end of a name and hashes its bytes. -/
structure Names (look : BaldStage.Lookup) (keys : bald_input_name.NameHashKeys (σ := σ)) : Prop where
  hashed : ∀ table off n h c, bald_input_name.c_str_hash2 keys table off = ok (n,h,c) →
    n.val.length = (BaldStage.text table off.val).length ∧ c.val = look.hash (BaldStage.text table off.val) ∧
      h.val % 16 = look.route (BaldStage.text table off.val)

/-- A row of the global table in the crate that the stages use. -/
def nameRow (m : GsymMeta) : bald_output_apply_types.bald_input_facts.member.GsymMeta := ⟨m.len,m.flags,m.h,m.c⟩

theorem table_small {d : Slice Std.U8} {sections link s} (h : StringsAt d sections link s) (small : d.val.length < 2^32) :
    s.val.length < 2^32 := by
  obtain ⟨x,_,_,_,⟨rows,_⟩ | ⟨_,rows⟩⟩ := h
  · rw [rows]
    simp only [field,List.length_take,List.length_drop]
    omega
  · rw [rows]; decide

/-- Without a cache or a scan before it, the parser hashes the names that the reference reads. -/
theorem names_indexed {look : BaldStage.Lookup} {keys} {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} (law : Names look keys) (o : ObjectOf d hs scan t a) (same_ : Carried a u.file)
    (reads : BaldStage.ReadsTables u (bytes d.val) f) (small : d.val.length < 2^32)
    (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow)
    (rows : List.Forall₂ (fun x m => Hashed keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) a.gsym_meta.val) :
    List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧ m.h.val % 16 = look.route s.name)
      u.file.gsym_meta.val (f.symbols.toList.drop u.file.first_global.val) := by
  obtain ⟨many,each_⟩ := reads.symbols
  have syms : u.file.symbols.val = t.symbols.val.map sym := by rw [same_.symbols,o.symbols]
  have first : u.file.first_global = t.first_global := by rw [same_.first_global,o.first_global]
  rw [syms,List.length_map] at many
  rw [carried,first]
  obtain ⟨len,row⟩ := List.forall₂_iff_get.mp rows
  refine List.forall₂_iff_get.mpr ⟨by simp only [List.length_map,List.length_drop,Array.length_toList] at *; omega,fun i lt rt => ?_⟩
  simp only [List.length_map] at lt
  have here := row i (by omega) lt
  simp only [List.get_eq_getElem,List.getElem_drop,List.getElem_map] at here ⊢
  simp only [List.length_drop,Array.length_toList] at rt
  have at_ : t.first_global.val + i < t.symbols.val.length := by omega
  have same_name := (each_ (t.first_global.val + i) (sym t.symbols.val[t.first_global.val + i]) f.symbols[t.first_global.val + i]
    (by rw [syms,List.getElem?_map,List.getElem?_eq_getElem at_]; rfl) (Array.getElem?_eq_getElem (by omega))).spelling
  rw [same_.strtab,o.strtab] at same_name
  change BaldStage.text t.strtab (Sym.st_name t.symbols.val[t.first_global.val + i]).val = _ at same_name
  obtain ⟨n,run,length⟩ := here
  obtain ⟨len_,hash,route⟩ := law.hashed _ _ _ _ _ run
  rw [same_name] at len_ hash route
  refine ⟨?_,hash,route⟩
  show (a.gsym_meta.val[i]).len.val = _
  rw [length,len_,Nat.mod_eq_of_lt]
  · simp
  · have bound : t.strtab.val.length < 2^32 := by
      cases e : scan.symtab with
      | none => rw [(o.tables.none_ e).1] at at_; simp at at_
      | some j =>
        obtain ⟨x,_,_,_,_,strings,_⟩ := o.tables.some_ j e
        exact table_small strings small
    rw [← same_name]
    refine Nat.lt_of_le_of_lt ?_ bound
    unfold BaldStage.text
    refine Nat.le_trans (List.takeWhile_prefix _).length_le ?_
    simp

#print axioms names_indexed
end bald_input_parse
