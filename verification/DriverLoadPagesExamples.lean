import DriverLoadPages

/-! RX headers and code followed by RW data and a zero-fill tail. -/
namespace DriverLoadPages.Examples
open LinkReference Relr.Elf Relr.Dynamic.Place SystemLink.Meaning

private def groups : List Group :=
  [⟨.headers 176,5,[⟨8,16,6,false,false,false⟩]⟩,
   ⟨.after false 8,6,[⟨8,8,3,false,false,false⟩,⟨4088,8,3,true,false,false⟩]⟩]

private def layout : List Load :=
  [⟨0x400000,0,0x400000,5,184,184,[⟨0x4000b0,176,0x4000b0⟩]⟩,
   ⟨0x4010b8,184,0x4010b8,6,4096,8,
    [⟨0x4010b8,184,0x4010b8⟩,⟨0x4010c0,192,0x4010c0⟩]⟩]

private def cells (addr : Nat) : List Cell :=
  elfHeader 0 0x4000b0 2 0 0 ++
    programCells 64 (.linear ⟨1,0,0x400000,184,184⟩ 5 4096) ++
    programCells 120 (.linear ⟨1,184,addr,8,4096⟩ 6 4096) ++
    [⟨176,8,0x050f0000003cb8⟩,⟨184,8,42⟩]

private def image (addr : Nat) : ByteArray :=
  ⟨((cells addr).flatMap fun c => digits c.width c.val).toArray⟩

private def succeeds (b : ByteArray) : Bool :=
  match File.open b (some (0,0)) with
  | .ok _ => true
  | .error _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

#guard Cell.pack 192 (cells 0x4010b8) == some (image 0x4010b8)

theorem multiLoad : ∃ f, File.open (image 0x4010b8) (some (0,0)) = .ok f ∧
    f.view.kind = 2 ∧ f.view.segments.length = 2 ∧
    ∀ p w, (Case.mk p w f).pages = true := by
  obtain ⟨ok,fixed,rows⟩ : succeeds (image 0x4010b8) = true ∧
      number (image 0x4010b8) 16 2 = 2 ∧ decoded (image 0x4010b8) = layout.map segment :=
    by decide +kernel
  unfold succeeds at ok
  split at ok
  · rename_i f h
    have placed : loads 4096 ⟨0x400000,0⟩ groups = some layout := by decide +kernel
    refine ⟨f,h,(DriverLoadAlign.opened h).2.trans fixed,?_,
      ofOpen (by simp [Ordinary,groups]) placed (by decide +kernel) h (by rw [rows]; rfl)
        (by rw [rows]; unfold uniqueExtras; decide +kernel)⟩
    rw [(opened h).1,rows]
    rfl
  · exact Bool.noConfusion ok

private theorem fails {b : ByteArray} (ok : succeeds b = true)
    (fixed : number b 16 2 = 2)
    (aligned : (DriverLoadAlign.rows b).all (fun (s,_,a) =>
      s.kind == 1 && a == 4096 && s.vaddr % 4096 == s.offset % 4096) = true)
    (bad : let ss := decoded b
           (ss.all (fun s => s.vaddr+s.memsz ≤ 2^47) &&
             (ss.zip (ss.drop 1)).all fun (s,t) =>
               CoreLink.Layout.alignUp (s.vaddr+s.memsz) 4096 ≤ t.vaddr/4096*4096) = false) :
    ∃ f, File.open b (some (0,0)) = .ok f ∧
      ∀ p w, (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = false := by
  unfold succeeds at ok
  split at ok
  · rename_i f h
    obtain ⟨access,kind⟩ := DriverLoadAlign.opened h
    simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at aligned
    refine ⟨f,h,fun p w => ⟨?_,?_⟩⟩
    · simp only [Case.stepped,Case.view,access,kind,fixed,List.all_eq_true]
      rintro ⟨s,flags,a⟩ mem
      obtain ⟨⟨load,eq⟩,same⟩ := aligned _ mem
      change s.kind = 1 at load
      change a = 4096 at eq
      change s.vaddr % 4096 = s.offset % 4096 at same
      simp [load,eq,same,show (4096 : Nat).log2 = 12 by decide]
    · have all : (decoded b).filter (·.kind == 1) = decoded b := by
        apply List.filter_eq_self.mpr
        intro s m
        obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
        exact beq_iff_eq.mpr (aligned r mem).1.1
      apply Bool.eq_false_iff.mpr
      intro good
      simp only [Case.pages,Case.view,(opened h).1,all,Bool.and_eq_true,List.all_eq_true] at good
      exact Bool.noConfusion (bad.symm.trans (Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun s m => (good.1.1 s m).2,List.all_eq_true.mpr good.1.2⟩))
  · exact Bool.noConfusion ok

-- Bundle all four premises of fails so the kernel can share reductions of the same image.
-- The code ends exactly where data starts, inside the same virtual page.
theorem overlap : ∃ f, File.open (image 0x4000b8) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = false :=
  And.elim (And.elim (And.elim fails)) (by decide +kernel)

-- Only the BSS tail crosses the address ceiling.
theorem tooHigh : ∃ f, File.open (image (2^47-4096+184)) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = false :=
  And.elim (And.elim (And.elim fails)) (by decide +kernel)

#print axioms multiLoad
#print axioms overlap
#print axioms tooHigh
end DriverLoadPages.Examples
