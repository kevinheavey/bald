import ImageStageProofs

/-! Recover the fixed executable's load constraints from the layout and
the program headers in the bytes passed to the system reader. -/
namespace DriverLoadAlign
open Relr Relr.Elf SystemLink SystemLink.Meaning SystemLink.Stages

/-- The ELF64 fields relevant to access, including p_align. -/
def rows (b : ByteArray) : List Header :=
  let f := Machine.x86.format
  let (start,count) := f.programs b
  let ps := (List.range count).map fun i => f.readProgram b (start+f.program*i)
  ps.map fun p => (⟨p.kind,p.offset,p.addr,p.filesz,p.memsz⟩,p.flags,p.align)

private theorem nextStep {x : Except String α} {k : α → Except String β} {v : β}
    (ok : x >>= k = .ok v) : ∃ a, k a = .ok v := by
  obtain ⟨a,_,h⟩ := CoreLink.bind_ok.mp ok
  exact ⟨a,h⟩

/-- Even when the reader builds its relocation index, the program headers
and file type still come from this file. -/
theorem opened {b startup f} (ok : File.open b startup = .ok f) :
    f.view.access = rows b ∧ f.view.kind = number b 16 2 := by
  unfold File.open at ok
  split at ok
  · rename_i v read
    cases ok
    unfold View.read at read
    obtain ⟨w,parsed,done⟩ := CoreLink.bind_ok.mp read
    split at done
    · cases done
      change w.access = rows b ∧ w.kind = number b 16 2
      -- Skip each successful action up to the packed relocation decoder.
      obtain ⟨_,h⟩ := nextStep parsed
      obtain ⟨_,h⟩ := nextStep h
      obtain ⟨_,h⟩ := nextStep h
      -- Both the dynamic and startup paths resume at this continuation.
      extract_lets at h
      rename_i k
      have reaches : ∃ z, k z = .ok w := by
        split at h
        · obtain ⟨_,h⟩ := nextStep h
          obtain ⟨_,h⟩ := nextStep h
          exact nextStep h
        · obtain ⟨_,h⟩ := nextStep h
          split at h
          · exact nextStep h
          · split at h <;> exact nextStep h
        · exact nextStep h
      obtain ⟨⟨ts,direct⟩,hk⟩ := reaches
      obtain ⟨_,hk⟩ := nextStep hk
      split at hk
      · obtain ⟨_,hk⟩ := nextStep hk
        obtain ⟨_,hk⟩ := nextStep hk
        -- All PLT table choices feed the same final view constructor.
        extract_lets finish at hk
        have ends : ∃ j, finish j = .ok w := by
          split at hk
          · exact nextStep hk
          · exact nextStep hk
          · obtain ⟨_,hk⟩ := nextStep hk
            split at hk <;> exact nextStep hk
          · exact nextStep hk
        obtain ⟨_,last⟩ := ends
        obtain ⟨⟨_,_,_⟩,last⟩ := nextStep last
        obtain ⟨_,last⟩ := nextStep last
        cases last
        exact ⟨rfl,rfl⟩
      · cases hk
    · cases done
  · cases ok

variable {x : LayoutInput} {l : LayoutResult}

/-- The layout checks powers by searching exponents. The loader uses log2. -/
theorem load (good : l.Serves x) {s : Mapping.Segment} {flags a : Nat}
    (mem : (s,flags,a) ∈ l.image.headers) (kind : s.kind = 1) :
    a % 4096 = 0 ∧ 2 ^ a.log2 = a ∧ s.vaddr % a = s.offset % a := by
  have check : l.image.stepped x.setting l.rooms = true :=
    good ("stated alignment",l.image.stepped x.setting l.rooms)
      (by simp [LayoutResult.conditions,LayoutImage.parts])
  unfold LayoutImage.stepped at check
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).1 _
    (LayoutImage.mem_loads.mpr ⟨mem,kind⟩)
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at row
  obtain ⟨⟨page,_,_,rfl⟩,same⟩ := row
  exact ⟨page,by rw [Nat.log2_two_pow],same⟩

/-- A TLS template can use a subset of the input sections in any order.
The unused sections account for discarded inputs. -/
def template (ds : List Contribution) (a : Nat) : Nat :=
  CoreLink.Layout.alignUp (ds.foldl (fun n d => CoreLink.Layout.alignUp n d.align + d.size) 0) a

def Packed (p : Selection) (l : LayoutResult) : Prop :=
  ∀ h ∈ l.image.headers, h.1.kind = 7 →
    ∃ used unused, (used ++ unused).Perm
      ((p.link.source.files.toList.flatMap fun f => f.sections.toList).filter Contribution.tls) ∧
      h.1.memsz ≤ template used h.2.2

private def cost (d : Contribution) := d.size + d.align

private theorem pad (n a : Nat) : CoreLink.Layout.alignUp n a ≤ n+a := by
  by_cases h : a = 0
  · simp [h,CoreLink.Layout.alignUp]
  exact Nat.le_of_lt (CoreLink.Layout.alignUp_lt (Nat.pos_of_ne_zero h))

private theorem packedSize (ds : List Contribution) (n : Nat) :
    ds.foldl (fun m d => CoreLink.Layout.alignUp m d.align + d.size) n ≤ n + (ds.map cost).sum := by
  induction ds generalizing n with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,cost]
    have := ih (CoreLink.Layout.alignUp n d.align + d.size)
    have := pad n d.align
    omega

private theorem allowance (ds : List Contribution) (a : Nat) :
    ds.foldl (fun n d => if d.tls then n+d.size+d.align else n) a =
      a + ((ds.filter Contribution.tls).map cost).sum := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    cases h : d.tls <;> simp [h,cost,Nat.add_assoc]

/-- ET_EXEC needs no extra alignment for a load bias. For PT_TLS, charge
each padding gap to the following section and final rounding to p_align. -/
theorem stepped {c : Case} (good : l.Serves x) (heads : c.view.access = l.image.headers)
    (fixed : c.view.kind = 2) (tls : Packed c.program l) :
    c.stepped = true := by
  unfold Case.stepped
  rw [heads,List.all_eq_true]
  rintro ⟨s,f,a⟩ mem
  simp only [Bool.and_eq_true]
  constructor
  case right =>
    by_cases k : s.kind = 7
    · obtain ⟨used,unused,perm,fit⟩ := tls _ mem k
      rw [Bool.or_eq_true]
      right
      apply decide_eq_true
      simp only [← Array.foldl_toList,← List.foldl_flatMap]
      rw [allowance,Case.link,← (perm.map cost).sum_nat,List.map_append,List.sum_append]
      change s.memsz ≤ template used a at fit
      unfold template at fit
      exact Nat.le_trans fit (Nat.le_trans (pad ..) (by have := packedSize used 0; omega))
    · simp [k]
  by_cases k : s.kind = 1
  · obtain ⟨page,power,same⟩ := load good mem k
    simp [fixed,page,power,same]
  · simp [k]

/-- The writer need only establish the executable type and correspondence
of its serialized rows to the layout. The reader supplies the view. -/
theorem ofOpenPacked {b startup f} (good : l.Serves x) (ok : File.open b startup = .ok f)
    (written : rows b = l.image.headers) (fixed : number b 16 2 = 2)
    {p : Selection} (tls : Packed p l) (w : Places) :
    (Case.mk p w f).stepped = true :=
  stepped good ((opened ok).1.trans written) ((opened ok).2.trans fixed) tls

/-- Without PT_TLS the same bytes work for every selection and placement. -/
theorem ofOpen {b startup f} (good : l.Serves x) (ok : File.open b startup = .ok f)
    (written : rows b = l.image.headers) (fixed : number b 16 2 = 2)
    (plain : ∀ h ∈ l.image.headers, h.1.kind ≠ 7) (p : Selection) (w : Places) :
    (Case.mk p w f).stepped = true :=
  ofOpenPacked good ok written fixed (fun h mem k => False.elim (plain h mem k)) w

#print axioms ofOpen
end DriverLoadAlign
