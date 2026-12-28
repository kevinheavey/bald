import DriverBssBoundary

/-! Eight stored bytes after the headers, then an eight-byte RW tail.
The RELRO row ends before the next page boundary. -/
namespace DriverBssBoundary.Tests
open SystemLink SystemLink.Meaning Relr.Elf DriverBssEdges DriverMemoryImage

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def bytes : ByteArray :=
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 65536 ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let row := fun kind bits size align =>
    digits 4 kind ++ digits 4 bits ++ digits 8 0 ++ digits 8 65536 ++ digits 8 65536 ++
    digits 8 184 ++ digits 8 size ++ digits 8 align
  ⟨⟨header ++ row 1 6 192 4096 ++ row 0x6474e552 4 184 1 ++ digits 8 1⟩⟩

private def load : Short.Header := ⟨1,6,0,65536,184,192,4096⟩
private def relroRow : Short.Header := ⟨0x6474e552,4,0,65536,184,184,1⟩
private def variableData : Contribution := ⟨1,".bss",8,3,8,8,0,0,.empty,#[]⟩
private def s : OutputSection :=
  {name := ".data.rel.ro", kind := 1, flags := 3, region := .sealed,
   addr := 65712, offset := 176, size := 8}
private def z : OutputSection :=
  {name := ".bss", kind := 8, flags := 3, region := .data, align := 8,
   addr := 65720, offset := 184, size := 8, pieces := #[(0,0)]}

private def plan : Plan :=
  {options := {fixed := true, relro := true}, atoms := #[⟨0,variableData⟩],
   link := ⟨{globals := #["_edata","edata","__bss_start","_end","end"].map fun n => {name := n, owner := .layout true}},#[]⟩}

private def segment (r : Short.Header) : Segment :=
  ⟨r.kind,r.flags,r.offset,r.address,r.stored,r.size,r.align,r.address⟩

private def indexed := Layout.make plan 65536 176 #[s,z] #[segment load,segment relroRow] 1

private def x : Image :=
  { (default : Image) with
    plan := plan
    layout := { (default : Layout) with
      base := 65536, sections := #[s,z], atoms := #[65720], parts := {}, defined := {},
      segments := #[segment load,segment relroRow] } }

#guard indexed.atoms == x.layout.atoms && indexed.parts[".rela.plt"]?.isNone

private theorem shape : Shape x variableData s z := by
  refine ⟨⟨0,rfl⟩,rfl,rfl,by decide,rfl,rfl,by simp [z],rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,?_,rfl,rfl,by simp [x]⟩
  intro n
  simp [names,x,plan,splitName,endName,or_assoc]

private theorem rows : Short.headers bytes = [load,relroRow] := by rfl
private theorem loads : Short.loads bytes = [load] := by rw [Short.loads,rows]; rfl
private theorem kernelLoads : Short.Loads false bytes := by
  constructor
  · constructor
    · decide +kernel
    · rw [loads]
      simp only [List.mem_singleton,forall_eq]
      decide +kernel
    · rw [loads]
      exact .cons (by simp) .nil
  · rw [rows]
    simp [load,relroRow]
  · unfold Short.Visible
    rw [loads]
    exact ⟨load,by simp,by decide +kernel⟩

private theorem permitted : Permitted bytes x.plan.options.relro z.addr z.size := by
  apply afterRelro
  rw [rows]
  simp [load,relroRow,x,plan,z]

private def shifted (f : File) : Case :=
  let c := placed x bytes f
  {c with places := {c.places with edge := c.places.edge.insert "__bss_start" 65721}}

private theorem shiftedPlacement (f : File) : Placement (shifted f) variableData 65720 := by
  -- Check preservation on an arbitrary case, before reducing the fixture's layout.
  have keep (c : Case) (p : Placement c variableData 65720) :
      Placement {c with places := {c.places with edge := c.places.edge.insert "__bss_start" 65721}} variableData 65720 :=
    ⟨p.single,p.name,p.kind,p.flags,p.positive,p.aligned⟩
  exact keep _ (shape.placement bytes f)

theorem rejected (f : File) : (shifted f).edges = false := by
  have hit : (shifted f).places.edge["__bss_start"]? = some 65721 := by simp [shifted]
  apply Bool.eq_false_iff.mpr
  intro ok
  unfold Case.edges at ok
  have bad := List.all_eq_true.mp ok ("__bss_start",65721)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  obtain ⟨present,data,_⟩ := (shiftedPlacement f).facts
  have row := List.all_eq_true.mp bad (0,65720) (by simp [present])
  simp only [data] at row
  revert row
  decide +kernel

/-- The same opened file still passes the memory checks after moving
only the start symbol a byte into the variable. -/
theorem control : ∃ f, File.open bytes x.startup = .ok f ∧
    let c := placed x bytes f
    c.edges = true ∧ c.places.edge["__bss_start"]? = some 65720 ∧
    c.places.edge["_end"]? = some 65728 ∧ Memory bytes c 65720 65728 ∧
    (shifted f).edges = false ∧ Memory bytes (shifted f) 65720 65728 := by
  have ok : (match File.open bytes (some (0,0)) with
    | .ok _ => true | .error _ => false) = true := by decide +kernel
  split at ok
  · rename_i f opened
    rw [← shape.startup] at opened
    have mem : load ∈ Short.loads bytes := by simp [loads]
    obtain ⟨_,_,edges,start,stop,good⟩ := DriverBssBoundary.boundary shape opened
      kernelLoads mem rfl (by decide) (by decide) permitted
    obtain ⟨sections,guarded,applied,words,tail⟩ := DriverMemoryImage.image (c := shifted f) (start := 0) opened
      shape.startup kernelLoads (shiftedPlacement f) mem rfl (by decide) (by decide) permitted
    rw [(shape.symbols bytes f "__bss_start" (.inl (.inr (.inr rfl)))).2,
      (shape.symbols bytes f "_end" (.inr (.inl rfl))).2] at good
    refine ⟨f,opened,edges,start,stop,good,rejected f,sections,guarded,applied,words,?_⟩
    intro a lo hi
    have byte := tail (a-65720) (by change a-65720 < 8; omega)
    rwa [Nat.add_sub_of_le lo] at byte
  · exact nomatch ok

#print axioms rejected
#print axioms control
end DriverBssBoundary.Tests
