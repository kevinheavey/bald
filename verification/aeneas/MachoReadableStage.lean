import MachoHeaderStage
import MachoLinkBaldReadable

/-! dyld, the kernel and the unwinder can read a file that starts with the header and load commands of Bald's `write_commands`:
`Readable` of `MachoLinkStages`, given what the layout and the tables owe. -/
open Aeneas Aeneas.Std Result
open MachoLink.Loads (Commands Follow Alike Listed titled)
open MachoOctets (octets)
open MachoCommandPuts MachoCommandSegments MachoCommandWriter MachoCommandHeader MachoCommandWhole MachoHeaderStage
open bald_macho_commands
namespace MachoReadableStage
set_option linter.unusedSimpArgs false

/-- The places and sizes of the tables in `__LINKEDIT`, in the order of the file. -/
def tabled (l : CommandLinkedit) (signed : Bool) : List (Nat × Nat) :=
  [(l.rebase.offset.val,l.rebase.size.val),(l.bind.offset.val,l.bind.size.val),(l.weak_bind.offset.val,l.weak_bind.size.val),(l.chained.offset.val,l.chained.size.val),
    (l.export.offset.val,l.export.size.val),(l.func_starts.offset.val,l.func_starts.size.val),(l.data_in_code.offset.val,l.data_in_code.size.val),
    (l.symoff.val,16*l.nsyms.val),(l.indirect_off.val,4*l.nindirect.val),(l.stroff.val,l.strsize.val)] ++
  if signed then [(l.code_sig.offset.val,l.code_sig.size.val)] else []

/-- **What the writer's input says of memory and tables.** The layout of `__LINKEDIT` gives `tables` (`MachoLinkeditPlace`). -/
structure Sound (c : CommandInputs) (arch : MachoLink.Arch) (size : Nat) : Prop where
  /-- No segment with data starts with an access that it may not have, or with writable code. -/
  access : ∀ t ∈ c.segments.data_segs.val, (∀ k < 3, MachoLink.Image.bit t.initprot.bv.toNat k = true → MachoLink.Image.bit t.maxprot.bv.toNat k = true) ∧
    (arch ≠ .x64 → ¬(MachoLink.Image.bit t.initprot.bv.toNat 1 = true ∧ MachoLink.Image.bit t.initprot.bv.toNat 2 = true))
  /-- Nothing in a program is on the first page of memory. -/
  null : isProgram c.header.mode = true → arch.page ≤ c.segments.base.val ∧ arch.page ≤ c.segments.linkedit_vmaddr.val ∧
    ∀ t ∈ c.segments.data_segs.val, arch.page ≤ t.vmaddr.val
  tables : Follow c.segments.linkedit_fileoff.val (tabled c.linkedit (!c.header.options.no_code_signature)) size
  ends : c.segments.linkedit_fileoff.val+c.segments.linkedit_size.val = size
  symbols : c.linkedit.symoff.val ≤ size

/-- **The writer gets the places that the layout chose** (`Sound.tables`). `is` and `f` are what `place_follows` in `MachoLinkeditPlace` says of them. An entry of the
symbol table has 16 bytes, and an indirect one has 4. -/
theorem tables_follow {places : Array Std.U32 11#usize} {sizes : Array Std.U32 9#usize} {last : Array Std.U32 2#usize} {symbols : SymbolCounts} {l : CommandLinkedit}
    (run : CommandLinkedit.new places sizes last symbols = ok l) {at_ : List Nat} {names final start e : Nat} {signed : Bool}
    (is : places.val.map (·.val) = at_ ++ [names,final]) (counts : (sizes.val.map (·.val)).drop 7 = [16*symbols.total.val,4*symbols.indirect.val])
    (f : ∀ strings signature : Nat, last.val.map (·.val) = [strings,signature] →
      Follow start (at_.zip (sizes.val.map (·.val)) ++ [(names,strings)] ++ (if signed then [(final,signature)] else [])) e) :
    Follow start (tabled l signed) e := by
  match places, sizes, last, run, is, counts, f with
  | ⟨.cons p0 (.cons p1 (.cons p2 (.cons p3 (.cons p4 (.cons p5 (.cons p6 (.cons p7 (.cons p8 (.cons p9 (.cons p10 .nil))))))))))⟩,
    ⟨.cons s0 (.cons s1 (.cons s2 (.cons s3 (.cons s4 (.cons s5 (.cons s6 (.cons s7 (.cons s8 .nil))))))))⟩, ⟨.cons l0 (.cons l1 .nil)⟩, run, is, counts, f =>
    have f : Follow start (at_.zip [s0.val,s1.val,s2.val,s3.val,s4.val,s5.val,s6.val,s7.val,s8.val] ++ [(names,l0.val)] ++
      (if signed then [(final,l1.val)] else [])) e := f l0.val l1.val rfl
    have is : at_ ++ [names,final] = [p0.val,p1.val,p2.val,p3.val,p4.val,p5.val,p6.val,p7.val,p8.val] ++ [p9.val,p10.val] := is.symm
    obtain ⟨rfl,is⟩ := List.append_inj' is rfl
    obtain ⟨rfl,rfl⟩ : names = p9.val ∧ final = p10.val := by simpa using is
    obtain ⟨c7,c8⟩ : s7.val = 16*symbols.total.val ∧ s8.val = 4*symbols.indirect.val := by
      have counts : [s7.val,s8.val] = _ := counts
      simpa using counts
    have next_ {β} {n : Std.Usize} {v : Array Std.U32 n} {i : Std.Usize} {f : Std.U32 → Result β} {r : β} (x) (h : v.val[i.val]? = some x)
        (run : (Array.index_usize v i >>= f) = ok r) : f x = ok r := by
      obtain ⟨y,picked,run⟩ := LoopInverse.step run
      unfold Array.index_usize at picked
      rw [show v[i]? = some x from h] at picked
      exact got picked ▸ run
    simp only [CommandLinkedit.new,Payload.new,bind_ok] at run
    replace run := next_ p0 rfl run; replace run := next_ s0 rfl run; replace run := next_ p1 rfl run; replace run := next_ s1 rfl run
    replace run := next_ p2 rfl run; replace run := next_ s2 rfl run; replace run := next_ p3 rfl run; replace run := next_ s3 rfl run
    replace run := next_ p4 rfl run; replace run := next_ s4 rfl run; replace run := next_ p5 rfl run; replace run := next_ s5 rfl run
    replace run := next_ p6 rfl run; replace run := next_ s6 rfl run; replace run := next_ p7 rfl run; replace run := next_ p8 rfl run
    replace run := next_ p9 rfl run; replace run := next_ l0 rfl run; replace run := next_ p10 rfl run; replace run := next_ l1 rfl run
    obtain rfl := got run
    simpa [tabled,c7,c8] using f

theorem placed_same (a b : Std.U32) {n : Nat} (h : n = 0 ↔ b.val = 0) : n ≠ 0 → place a b = a.val := by
  intro some_
  unfold place
  rw [ite_eq_right (fun z => some_ (h.mpr z))]

theorem ordered_follow {c : CommandInputs} {sections : List bald_macho_core.OutSec} {text_out : List Std.U32} {flags : Nat} {u : List UInt8} {a e : Nat}
    (f : Follow a (tabled c.linkedit (!c.header.options.no_code_signature)) e) : Follow a ({commandsOf c sections text_out flags with uuid := u} : Commands).ordered e := by
  have own (a b : Std.U32) : (place a b,b.val).2 = b.val ∧ (b.val ≠ 0 → (place a b,b.val).1 = a.val) := ⟨rfl,placed_same a b Iff.rfl⟩
  have four (a b : Std.U32) : (place a b,4*b.val).2 = 4*b.val ∧ (4*b.val ≠ 0 → (place a b,4*b.val).1 = a.val) := ⟨rfl,placed_same a b (by omega)⟩
  have back : Alike (if !c.header.options.no_code_signature then [(c.linkedit.code_sig.offset.val,c.linkedit.code_sig.size.val)] else [])
      (if c.header.options.no_code_signature then none else some (c.linkedit.code_sig.offset.val,c.linkedit.code_sig.size.val) : Option (Nat × Nat)).toList := by
    cases c.header.options.no_code_signature
    · exact .cons ⟨rfl,fun _ => rfl⟩ .nil
    · exact .nil
  unfold tabled at f
  unfold Commands.ordered commandsOf fixupsOf kindsOf
  dsimp only
  cases c.header.chained with
  | true =>
    have f := f.sublist (m := [(c.linkedit.chained.offset.val,c.linkedit.chained.size.val),(c.linkedit.export.offset.val,c.linkedit.export.size.val),
      (c.linkedit.func_starts.offset.val,c.linkedit.func_starts.size.val),(c.linkedit.data_in_code.offset.val,c.linkedit.data_in_code.size.val),
      (c.linkedit.symoff.val,16*c.linkedit.nsyms.val),(c.linkedit.indirect_off.val,4*c.linkedit.nindirect.val),(c.linkedit.stroff.val,c.linkedit.strsize.val)] ++ _)
      (List.Sublist.append_right (.cons _ (.cons _ (.cons _ (List.Sublist.refl _)))) _)
    exact f.same (.cons (own _ _) (.cons (own _ _) (.cons (own _ _) (.cons ⟨rfl,fun _ => rfl⟩ (.cons ⟨rfl,fun _ => rfl⟩ (.cons (four _ _) (.cons ⟨rfl,fun _ => rfl⟩ back)))))))
  | false =>
    have f : Follow a ([(c.linkedit.rebase.offset.val,c.linkedit.rebase.size.val),(c.linkedit.bind.offset.val,c.linkedit.bind.size.val),
      (c.linkedit.weak_bind.offset.val,c.linkedit.weak_bind.size.val),(c.linkedit.export.offset.val,c.linkedit.export.size.val),
      (c.linkedit.func_starts.offset.val,c.linkedit.func_starts.size.val),(c.linkedit.data_in_code.offset.val,c.linkedit.data_in_code.size.val),
      (c.linkedit.symoff.val,16*c.linkedit.nsyms.val),(c.linkedit.indirect_off.val,4*c.linkedit.nindirect.val),(c.linkedit.stroff.val,c.linkedit.strsize.val)] ++ _) e :=
      f.sublist (List.Sublist.append_right (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))) _)
    have f := f.same (.cons (own _ _) (.cons (own _ _) (.cons (own _ _) (.cons (own _ _) (.cons (own _ _) (.cons ⟨rfl,fun _ => rfl⟩ (.cons ⟨rfl,fun _ => rfl⟩
      (.cons (four _ _) (.cons ⟨rfl,fun _ => rfl⟩ back)))))))))
    -- Bald has no table for lazy bindings.
    rcases f with ⟨z1,f⟩ | ⟨l1,f⟩ <;> rcases f with ⟨z2,f⟩ | ⟨l2,f⟩ <;> rcases f with ⟨z3,f⟩ | ⟨l3,f⟩ <;>
      first
      | exact .inl ⟨z1,.inl ⟨z2,.inl ⟨z3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inl ⟨z1,.inl ⟨z2,.inr ⟨l3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inl ⟨z1,.inr ⟨l2,.inl ⟨z3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inl ⟨z1,.inr ⟨l2,.inr ⟨l3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inr ⟨l1,.inl ⟨z2,.inl ⟨z3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inr ⟨l1,.inl ⟨z2,.inr ⟨l3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inr ⟨l1,.inr ⟨l2,.inl ⟨z3,.inl ⟨rfl,f⟩⟩⟩⟩
      | exact .inr ⟨l1,.inr ⟨l2,.inr ⟨l3,.inl ⟨rfl,f⟩⟩⟩⟩

section
variable {c : CommandInputs} {sections : List bald_macho_core.OutSec} {text_out : List Std.U32} {flags : Nat} {u : List UInt8}

theorem closed {arch : MachoLink.Arch} {b : ByteArray} (s : Sound c arch b.size) : ({commandsOf c sections text_out flags with uuid := u} : Commands).Closed b where
  last := by
    refine ⟨_,List.getLast?_concat,?_,rfl,s.ends,ordered_follow s.tables⟩
    show titled (label (text "__LINKEDIT")) = _
    decide
  symbols := s.symbols

theorem guarded {arch : MachoLink.Arch} {size : Nat} (s : Sound c arch size) :
    ({commandsOf c sections text_out flags with uuid := u} : Commands).Guarded arch := by
  constructor
  · intro x hx
    change x ∈ segmentsOf c.header c.segments sections text_out at hx
    unfold segmentsOf pageZero at hx
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((hx | rfl) | ⟨t,ht,rfl⟩) | rfl
    · split at hx
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨fun k _ h => h,fun _ => by simp [segmentOf]; decide⟩
      · cases hx
    · exact ⟨fun k _ h => h,fun _ => by simp only [segmentOf]; decide⟩
    · exact s.access t ht
    · exact ⟨fun k _ h => h,fun _ => by simp only [segmentOf]; decide⟩
  · intro kind x hx some_
    have program : isProgram c.header.mode = true := by
      have : kindOf c.header.mode = 2 := kind
      revert this
      cases c.header.mode <;> decide
    obtain ⟨base,linkedit,data⟩ := s.null program
    change x ∈ segmentsOf c.header c.segments sections text_out at hx
    unfold segmentsOf pageZero at hx
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((hx | rfl) | ⟨t,ht,rfl⟩) | rfl
    · split at hx
      · obtain rfl := List.mem_singleton.mp hx
        exact absurd some_ (by simp only [segmentOf]; decide)
      · cases hx
    · exact base
    · exact data t ht
    · exact linkedit

theorem marked (p : Plain c.header c.segments) (bits : ∀ k ∈ [2,7,15,16,20,21,22,23], MachoLink.Image.bit flags k = flagged c.header sections k) :
    ({commandsOf c sections text_out flags with uuid := u} : Commands).Marked where
  entry := by
    have main := main_some c.header c.segments
    have install : (installOf c.header).isSome = isDylib c.header.mode := by unfold installOf; cases isDylib c.header.mode <;> rfl
    show (mainOf c.header c.segments).isSome = decide (kindOf c.header.mode = 2) ∧ (installOf c.header).isSome = decide (kindOf c.header.mode = 6)
    rw [main,install]
    have := p.loaded
    revert this
    cases c.header.mode <;> intro loaded <;> first | exact absurd rfl loaded | decide
  linked := (bits 2 (by simp)).trans rfl
  moves kind := by
    have kind : kindOf c.header.mode = 2 := kind
    refine (bits 21 (by simp)).trans ?_
    show isProgram c.header.mode = true
    have := p.loaded
    revert this kind
    cases c.header.mode <;> intro kind loaded <;> first | exact absurd rfl loaded | rfl | exact absurd kind (by decide)
  threads x hx r hr thread := by
    refine (bits 23 (by simp)).trans ?_
    have from_ : ∀ k, ∀ r ∈ (listed sections k).map rowOf, r.flags%256 = 0x13 → (sections.any fun s => s.flags.val%256 == 0x13) = true := by
      intro k r hr is
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨_,_,h⟩ := List.mem_filterMap.mp hs
      have is : s.flags.val%256 = 0x13 := is
      exact List.any_eq_true.mpr ⟨s,List.mem_of_getElem? h,by simpa using is⟩
    change x ∈ segmentsOf c.header c.segments sections text_out at hx
    unfold segmentsOf pageZero at hx
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((hx | rfl) | ⟨t,ht,rfl⟩) | rfl
    · split at hx
      · obtain rfl := List.mem_singleton.mp hx
        cases hr
      · cases hx
    · exact from_ _ r hr thread
    · exact from_ _ r hr thread
    · cases hr
  passes flag y hy re := by
    have flag := (bits 20 (by simp)).symm.trans flag
    simp only [flagged,Bool.and_eq_true,Bool.not_eq_true'] at flag
    obtain ⟨⟨s,k⟩,_,rfl⟩ := List.mem_map.mp (show y ∈ librariesOf c.header from hy)
    have re : loadingOf ((c.header.dylib_uses.val[k]?).getD unused) = .reexport := re
    cases e : c.header.dylib_uses.val[k]? with
    | none => rw [e] at re; simp [loadingOf,unused] at re
    | some use =>
      rw [e] at re
      have no := List.any_eq_false.mp flag.2 use (List.mem_of_getElem? e)
      have no : use.reexport = false := by simpa using no
      unfold loadingOf at re
      simp only [Option.getD_some,no,Bool.false_eq_true,ite_false] at re
      split at re <;> (try split at re) <;> cases re
end

/-- **The program's code** as the kernel finds it: Bald signs these numbers (`MachoSealAccepted`). -/
theorem text_found {c : CommandInputs} {sections : List bald_macho_core.OutSec} {text_out : List Std.U32} {flags : Nat} {u : List UInt8} {arch : MachoLink.Arch}
    {b : ByteArray} : let h := ({commandsOf c sections text_out flags with uuid := u} : Commands).runtime arch b
    ∃ t, h.segments.find? (·.region.name == "__TEXT") = some t ∧ t.region.offset = 0 ∧ t.region.stored = c.segments.text_filesize.val ∧
      (h.kind == MachoLink.Runtime.Header.kindExecute) = (kindOf c.header.mode == 2) := by
  intro h
  have title : titled (label (text "__TEXT")) = "__TEXT" := by decide
  have zero : titled (label (text "__PAGEZERO")) = "__PAGEZERO" := by decide
  let t : MachoLink.Loads.Segment := segmentOf "__TEXT".toByteArray.data.toList c.segments.base c.segments.text_vmsize 0#u64 c.segments.text_filesize 5#i32 5#i32 0#u32
  refine ⟨t.view,?_,rfl,rfl,rfl⟩
  show ((segmentsOf c.header c.segments sections text_out).map (·.1.view)).toArray.find? _ = _
  rw [List.find?_toArray]
  have here : (t.view.region.name == "__TEXT") = true := by
    show (titled (label (text "__TEXT")) == "__TEXT") = true
    rw [title]; rfl
  have first : ((pageZero c.header).map (·.1.view)).find? (·.region.name == "__TEXT") = none := by
    rw [List.find?_eq_none]
    intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    have : x.1.view.region.name = "__PAGEZERO" := by
      unfold pageZero at hx
      dsimp only at hx
      split at hx
      · obtain rfl := List.mem_singleton.mp hx; exact zero
      · cases hx
    rw [this]; decide
  unfold segmentsOf
  rw [List.append_assoc,List.append_assoc,List.map_append,List.find?_append,first,Option.none_or]
  show List.find? _ (t.view :: _) = _
  rw [List.find?_cons,here]

/-- **The file can be read.** `Stands` says what the writer's input stands for and `Sound` that its numbers are in order. The layout owes `Laid`, and those who
make the tables owe `Listed` and `Used`. -/
theorem header_readable {out out' : Slice Std.U8} {c : CommandInputs} {sections : Slice bald_macho_core.OutSec} {text_out : Slice Std.U32}
    {l : MachoLink.Meaning.Link} {at_} (m : Stands c sections.val text_out.val l)
    (run : write_commands out c sections text_out = ok (.Ok at_,out')) : ∃ flags p, at_ = some p ∧
      let all := commandsOf c sections.val text_out.val flags
      ∀ {u rest : List UInt8} {b : ByteArray} {v : MachoLink.View} {r : MachoLink.Runtime.Contents}, Stamped p.val u (octets out'.val) rest b →
        MachoLink.Image.read b = .ok v → Sound c l.job.arch b.size → ({all with uuid := u} : Commands).Laid l.job.arch b → Listed b v →
        r.header = ({all with uuid := u} : Commands).runtime l.job.arch b → Commands.Used r b (v.pointers.toList.filter (·.stage == .start)) →
        MachoLink.Meaning.Readable (MachoLink.Meaning.seen b v r) b := by
  obtain ⟨flags,p,said,bits,all⟩ := written_holds m run
  refine ⟨flags,p,said,?_⟩
  intro all' u rest b v r stamped read sound laid listed same used
  obtain ⟨g,holds⟩ := all stamped
  exact Commands.readable g m.arch holds read laid (guarded sound) (closed sound) (marked m.ready.plain bits) listed same used

#print axioms tables_follow
#print axioms text_found
#print axioms header_readable

end MachoReadableStage
