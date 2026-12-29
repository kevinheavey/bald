import PeExportMerge
import SpelledOrder
import PeBytes
import Straight

/-! Requests for exports as Bald has them: when two are the same, and what the table calls them. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge bald_pe_export_merge.bald_pe_export_request
open PeParts (spelled)
namespace ChosenRequest
set_option linter.unusedSimpArgs false

/-- A test always returns, and says whether `p` holds. -/
def Tells (m : Result Bool) (p : Prop) : Prop := ∃ b, m = ok b ∧ (b = true ↔ p)

theorem name_eq (a b : bstr.bstring.BString) : bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = ok (decide (a.bytes.val = b.bytes.val)) := by
  unfold bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq
  have whole (v : alloc.vec.Vec Std.U8) : ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v () = ok w ∧ w.val = v.val :=
    ⟨v.slice,by simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index,bind_ok],rfl⟩
  obtain ⟨x,one,xv⟩ := whole a.bytes
  obtain ⟨y,two,yv⟩ := whole b.bytes
  simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bind_ok,one,two]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,xv,yv]
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  rw [ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff])

theorem same_name {a b : bstr.bstring.BString} : a = b ↔ a.bytes.val = b.bytes.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases a; cases b
    congr 1
    exact alloc.vec.Vec.ext _ _ h

private theorem names (a b : bstr.bstring.BString) : Tells (bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b) (a = b) :=
  ⟨_,name_eq a b,by rw [same_name]; simp⟩

private theorem options {T : Type} {eq : core.cmp.PartialEq T T} (exact_ : ∀ a b, Tells (eq.eq a b) (a = b)) :
    ∀ a b : Option T, Tells (core.option.PartialEqOption.eq eq a b) (a = b)
  | none,none => ⟨true,rfl,by simp⟩
  | none,some _ => ⟨false,rfl,by simp⟩
  | some _,none => ⟨false,rfl,by simp⟩
  | some a,some b => by
    obtain ⟨t,run,is⟩ := exact_ a b
    exact ⟨t,by simpa [core.option.PartialEqOption.eq] using run,by simp [is]⟩

private theorem both {p : Prop} {m : Result Bool} {q : Prop} [Decidable p] (h : Tells m q) : Tells (if p then m else ok false) (p ∧ q) := by
  by_cases is : p
  · obtain ⟨t,run,tells⟩ := h
    exact ⟨t,by rw [ite_eq_left is,run],by simp [tells,is]⟩
  · exact ⟨false,by rw [ite_eq_right is],by simp [is]⟩

private theorem chain {m n : Result Bool} {p q : Prop} (one : Tells m p) (two : Tells n q) :
    Tells (do let b ← m; if b then n else ok false) (p ∧ q) := by
  obtain ⟨t,run,is⟩ := one
  obtain ⟨u,run2,is2⟩ := two
  cases t with
  | true => exact ⟨u,by simp [run,run2],by rw [is2]; simp [is.mp rfl]⟩
  | false => exact ⟨false,by simp [run],by have : ¬p := fun h => by simpa using is.mpr h
                                           simp [this]⟩

private theorem renames (a b : bald_pe_write_types.ExportRenames) :
    Tells (bald_pe_write_types.ExportRenames.Insts.CoreCmpPartialEqExportRenames.eq a b) (a = b) := by
  have := both (p := a.killed = b.killed) (both (p := a.unprefixed = b.unprefixed) (chain (options (eq := bstr.bstring.BString.Insts.CoreCmpPartialEqBString) names a.export_as b.export_as)
    (chain (options (eq := bstr.bstring.BString.Insts.CoreCmpPartialEqBString) names a.import_name b.import_name) (options (eq := bstr.bstring.BString.Insts.CoreCmpPartialEqBString) names a.mangled_from b.mangled_from))))
  obtain ⟨t,run,is⟩ := this
  refine ⟨t,run,is.trans ?_⟩
  cases a; cases b
  simp only [bald_pe_write_types.ExportRenames.mk.injEq]
  tauto

private theorem places (a b : Destination) : Tells (Destination.Insts.CoreCmpPartialEqDestination.eq a b) (a = b) := by
  refine ⟨_,rfl,?_⟩
  cases a <;> cases b <;> simp [Discriminant.read_discriminant,Destination.read_discriminant]

private theorem numbers (a b : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner) :
    Tells (core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq core.num.nonzero.ZeroablePrimitiveU16 core.cmp.PartialEqU16 a b) (a = b) := by
  refine ⟨decide (a.inner.val = b.inner.val),?_,?_⟩
  · simp [core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,core.num.nonzero.ZeroablePrimitiveU16]
  · obtain ⟨⟨a,_⟩⟩ := a
    obtain ⟨⟨b,_⟩⟩ := b
    simp

private theorem numberings (a b : ExportNumbering) : Tells (ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq a b) (a = b) := by
  have simple {t : Bool} {p : Prop} (run : ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq a b = ok t) (is : t = true ↔ p) :
      Tells (ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq a b) p := ⟨t,run,is⟩
  cases a <;> cases b
  case Named.Named n m =>
    obtain ⟨t,run,is⟩ := numbers n m
    exact ⟨t,by simpa [ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq,Discriminant.read_discriminant,ExportNumbering.read_discriminant]
      using run,by simp [is]⟩
  case Noname.Noname n m =>
    obtain ⟨t,run,is⟩ := numbers n m
    exact ⟨t,by simpa [ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq,Discriminant.read_discriminant,ExportNumbering.read_discriminant]
      using run,by simp [is]⟩
  all_goals
    refine simple (by simp [ExportNumbering.Insts.CoreCmpPartialEqExportNumbering.eq,Discriminant.read_discriminant,
      ExportNumbering.read_discriminant]; rfl) (by simp)

/-- **Bald compares whole requests.** -/
theorem request_eq (a b : ExportRequest) : Tells (ExportRequest.Insts.CoreCmpPartialEqExportRequest.eq a b) (a = b) := by
  have := both (p := a.data = b.data) (both (p := a.private = b.private) (both (p := a.constant = b.constant)
    (chain (names a.name b.name) (chain (names a.target b.target) (chain (places a.destination b.destination)
      (chain (numberings a.numbering b.numbering) (options (eq := core.cmp.PartialEqBox
        bald_pe_write_types.ExportRenames.Insts.CoreCmpPartialEqExportRenames) renames a.renames b.renames)))))))
  obtain ⟨t,run,is⟩ := this
  refine ⟨t,run,is.trans ?_⟩
  cases a; cases b
  simp only [ExportRequest.mk.injEq]
  tauto

/-! ## Copies -/

theorem name_clone (a : bstr.bstring.BString) : bstr.bstring.BString.Insts.CoreCloneClone.clone a = ok a := by
  obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := a.bytes.slice) (fun _ _ => rfl))
  subst e
  simp [bstr.bstring.BString.Insts.CoreCloneClone.clone,alloc.vec.CloneVec.clone,run]

private theorem option_clone {T : Type} {c : core.clone.Clone T} (same : ∀ a, c.clone a = ok a) (a : Option T) :
    core.option.CloneOption.clone c a = ok a := by
  cases a <;> simp [core.option.CloneOption.clone,same]

theorem request_clone (a : ExportRequest) : ExportRequest.Insts.CoreCloneClone.clone a = ok a := by
  have inner : ∀ r, bald_pe_write_types.ExportRenames.Insts.CoreCloneClone.clone r = ok r := by
    intro r
    unfold bald_pe_write_types.ExportRenames.Insts.CoreCloneClone.clone
    simp [option_clone (c := bstr.bstring.BString.Insts.CoreCloneClone) name_clone,lift]
  unfold ExportRequest.Insts.CoreCloneClone.clone
  simp [name_clone,lift,Destination.Insts.CoreCloneClone.clone,ExportNumbering.Insts.CoreCloneClone.clone,
    option_clone (c := core.clone.CloneBox bald_pe_write_types.ExportRenames.Insts.CoreCloneClone) inner]

/-! ## What the table says -/

/-- The name that the export table has. -/
def listed (r : ExportRequest) : List Std.U8 := match r.renames with
  | some ⟨_,some n,_,_,_⟩ => n.bytes.val
  | _ => r.name.bytes.val

theorem table_name (r : ExportRequest) : ∃ s, r.table_name = ok s ∧ s.val = listed r := by
  unfold ExportRequest.table_name ExportRequest.export_as
  rcases h : r.renames with _ | ⟨k,_ | n,i,m,u⟩
  all_goals simp [h,listed,core.option.Option.as_ref,core.option.Try.branch,core.option.FromResidual.from_residual,core.option.Option.map,
    bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bstr.ext_slice.ByteSlice.as_bstr.default,
    ExportRequest.export_as.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringShared2BStr.call_once,
    ExportRequest.export_as.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BStringShared2BStr,
    SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes,core.option.Option.unwrap_or,PeBytes.viewed]

/-- The number that the request asks for. -/
def number (r : ExportRequest) : Option Std.U16 := match r.numbering with
  | .Named n | .Noname n => some n.inner.val
  | _ => none

def nameless (r : ExportRequest) : Bool := match r.numbering with
  | .Noname _ | .GnuAutoNoname => true
  | _ => false

def forward (r : ExportRequest) : Bool := match r.destination with
  | .Forwarder => true
  | .Local => false

theorem ordinal_ok (r : ExportRequest) : r.ordinal = ok (number r) := by
  unfold ExportRequest.ordinal ExportNumbering.number number
  cases r.numbering <;> simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleNonZeroT,
    P.Insts.CoreOpsFunctionFnOnceTupleNonZeroT.call_once,core.num.nonzero.ZeroablePrimitiveU16]

theorem noname_ok (r : ExportRequest) : r.noname = ok (nameless r) := by
  unfold ExportRequest.noname ExportNumbering.noname nameless
  cases r.numbering <;> rfl

theorem forward_ok (r : ExportRequest) : r.is_forwarder = ok (forward r) := by
  unfold ExportRequest.is_forwarder forward
  cases r.destination <;> simp [Destination.Insts.CoreCmpPartialEqDestination.eq,Discriminant.read_discriminant,Destination.read_discriminant]

theorem text_eq (a : bstr.bstring.BString) (s : bstr.bstr.BStr) :
    bstr.bstring.BString.Insts.CoreCmpPartialEqSharedABStr.eq a s = ok (decide (a.bytes.val = s.val)) := by
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  unfold bstr.bstring.BString.Insts.CoreCmpPartialEqSharedABStr.eq
  simp only [core.convert.AsRefShared.as_ref,bstr.bstr.BStr.Insts.CoreConvertAsRefSliceU8,bstr.bstr.BStr.Insts.CoreConvertAsRefSliceU8.as_ref,
    bstr.bstr.BStr.as_bytes,bstr.bstring.BString.as_bytes,bind_ok,bind_tc_ok]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,ok.injEq,PeBytes.viewed]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff])

#print axioms request_eq
#print axioms request_clone
#print axioms table_name
#print axioms ordinal_ok
end ChosenRequest
