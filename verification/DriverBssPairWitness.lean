import DriverBssPair
import SystemLinkWrite
import LinkEvaluate

/-! Run the static layout indexer and writer on adjacent data and BSS.
The first byte of the section name table is zero. Increasing p_filesz by
one maps that zero without moving either the atom or the memory limit. -/
namespace DriverBssPair.Witness
open SystemLink SystemLink.Meaning DriverBssBoundary DriverBssEdges DriverMemoryImage

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def variableData : Contribution := ⟨1,".bss",8,3,8,8,0,0,.empty,#[]⟩

def plan : Plan :=
  {options := {fixed := true}, atoms := #[⟨0,variableData⟩],
   link := ⟨{globals := #["_edata","edata","__bss_start","_end","end"].map fun n =>
     {name := n, owner := .layout true}},#[]⟩}

def data : OutputSection :=
  {name := ".data", kind := 1, flags := 3, region := .data, align := 8,
   size := 8, data := #[(0,⟨#[42,0,0,0,0,0,0,0]⟩)]}
def bss : OutputSection :=
  {name := ".bss", kind := 8, flags := 3, region := .data, align := 8,
   size := 8, pieces := #[(0,0)]}

def s := {data with addr := 0x4010e8, offset := 232, load := 0x4010e8}
def z := {bss with addr := 0x4010f0, offset := 240, load := 0x4010f0}

set_option cbv.maxSteps 100000000
/- The writable LOAD shares the file page of the headers, with a
different virtual page. Use the same displacement within both pages. -/
evaluated layout : Layout := Layout.make plan 0x400000 232 #[s,z]
  #[⟨1,4,0,0x400000,232,232,4096,0x400000⟩,
    ⟨1,6,232,0x4010e8,8,16,4096,0x4010e8⟩,
    ⟨0x6474e551,6,0,0,0,0,16,0⟩] 1

noncomputable def x : Image := { (default : Image) with plan := plan, layout := layout }

reach body fileHeader segmentTable directory from SystemLinkWrite in SystemLink.Image

noncomputable def lead : ByteArray := fileHeader x (directory x).2 ++ segmentTable x
noncomputable def tail : ByteArray := (directory x).1

noncomputable def bytes : ByteArray := match body x with
  | .ok inner => ((CoreLink.Patch.put inner 0 lead).toOption.getD .empty) ++ tail
  | .error _ => .empty

theorem written : x.write = .ok bytes := by
  have no : x.layout.has ".eh_frame_hdr" = false := by decide_cbv
  unfold Image.write
  simp only [no,Bool.false_eq_true,ite_false]
  kernel_rfl

noncomputable def changed := bytes.set! (64+56+32) 9

private theorem shape : Shape x variableData s z := by
  refine ⟨⟨0,rfl⟩,?_,rfl,by decide +kernel,rfl,rfl,by simp [z,bss],rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,?_,rfl,rfl,?_⟩
  · kernel_rfl
  · intro n
    simp [names,x,plan,splitName,endName,or_assoc]
  · decide_cbv

def ro : Short.Header := ⟨1,4,0,0x400000,232,232,4096⟩
def rw (n : Nat) : Short.Header := ⟨1,6,232,0x4010e8,n,16,4096⟩
def stack : Short.Header := ⟨0x6474e551,6,0,0,0,0,16⟩

private def succeeds (b : ByteArray) : Bool :=
  match File.open b (some (0,0)) with | .ok _ => true | .error _ => false

private abbrev Readable (b : ByteArray) : Prop :=
  succeeds b = true ∧
    (Short.num b 0 6 = 0x0102464c457f ∧ Short.num b 16 2 = 2 ∧
      Short.num b 18 2 = 62 ∧ Short.num b 54 2 = 56) ∧
    (Short.num b 32 8 = 64 ∧ Short.num b 56 2 = 3) ∧
    241 ≤ b.size

/- Check both views together so the kernel can reuse the writer reduction. -/
private theorem observations :
    (Short.headers bytes, Short.headers changed,
      decide (Readable bytes ∧ Readable changed ∧ Short.byte changed 240 = 0)) =
    ([ro,rw 8,stack], [ro,rw 9,stack], true) := by kernel_rfl

private theorem goodRows : Short.headers bytes = [ro,rw 8,stack] :=
  congrArg Prod.fst observations
private theorem badRows : Short.headers changed = [ro,rw 9,stack] :=
  congrArg (·.2.1) observations
private theorem facts : Readable bytes ∧ Readable changed ∧ Short.byte changed 240 = 0 :=
  of_decide_eq_true (congrArg (·.2.2) observations)

private theorem check {b : ByteArray} {n : Nat}
    (rows : Short.headers b = [ro,rw n,stack]) (width : n = 8 ∨ n = 9)
    (elf : Short.num b 0 6 = 0x0102464c457f ∧ Short.num b 16 2 = 2 ∧
      Short.num b 18 2 = 62 ∧ Short.num b 54 2 = 56)
    (ph : Short.num b 32 8 = 64 ∧ Short.num b 56 2 = 3)
    (length : 241 ≤ b.size) :
    Pair x s z b (rw n) ∧ Short.Loads false b := by
  have loads : Short.loads b = [ro,rw n] := by rw [Short.loads,rows]; rfl
  constructor
  · rcases width with rfl | rfl <;>
      exact ⟨by simp [loads],rfl,by decide,rfl,rfl,by decide +kernel,by decide,rfl⟩
  constructor
  · refine ⟨elf,?_,?_⟩
    · rw [loads]
      intro r m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl
      · exact ⟨rfl,by decide,.inr (Nat.le_trans (by decide) length),by decide,by decide⟩
      · rcases width with rfl | rfl <;>
          exact ⟨rfl,by decide,.inr (Nat.le_trans (by decide) length),by decide,by decide⟩
    · rw [loads]
      rcases width with rfl | rfl <;> decide +kernel
  · rw [rows]
    simp [ro,rw,stack]
  · unfold Short.Visible
    rw [loads,ph.1,ph.2]
    exact ⟨ro,by simp,by decide⟩

private theorem opens {b : ByteArray} (ok : succeeds b = true) :
    ∃ f, File.open b x.startup = .ok f := by
  rw [shape.startup]
  unfold succeeds at ok
  split at ok
  · exact ⟨_,by assumption⟩
  · contradiction

theorem witness : ∃ f, File.open bytes x.startup = .ok f ∧
    let c := placed x bytes f
    c.edges = true ∧ c.places.edge["__bss_start"]? = some 0x4010f0 ∧
    c.places.edge["_end"]? = some 0x4010f8 ∧
    DriverBssMemory.Tail bytes (rw 8) 0x4010f0 8 ∧ Memory bytes c 0x4010f0 0x4010f8 := by
  obtain ⟨read,elf,ph,len⟩ := facts.1
  obtain ⟨f,ok⟩ := opens read
  obtain ⟨p,l⟩ := check goodRows (.inl rfl) elf ph len
  have allowed : Permitted bytes x.plan.options.relro z.addr z.size := by
    unfold Permitted
    rw [goodRows]
    trivial
  exact ⟨f,ok,exactPair shape p ok l allowed (by kernel_rfl)⟩

theorem overlap : Short.Loads false changed ∧ Short.byte changed 240 = 0 ∧
    ∃ f, File.open changed x.startup = .ok f ∧
      (placed x changed f).edges = true ∧ (placed x changed f).sections = false := by
  obtain ⟨⟨read,elf,ph,len⟩,zero⟩ := facts.2
  obtain ⟨f,ok⟩ := opens read
  obtain ⟨p,l⟩ := check badRows (.inr rfl) elf ph len
  obtain ⟨edges,iff⟩ := sharp shape p ok
  exact ⟨l,zero,f,ok,edges,Bool.eq_false_iff.mpr fun h =>
    (by decide +kernel : (rw 9).offset + (rw 9).stored ≠ x.layout.fileEnd) (iff.mp h)⟩

#print axioms layout_is
#print axioms written
#print axioms witness
#print axioms overlap
end DriverBssPair.Witness
