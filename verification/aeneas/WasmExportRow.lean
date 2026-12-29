import ParseRun
import WasmBytes
import WasmImageSections

/-! The rows of the export section that `bald_wasm_image_sections` makes for single exports, and the globals that hold
exported addresses. Each run is read backwards. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun
open WasmLink.Tables (Constant expression)
namespace WasmExportRow
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Global := Std.U32 × alloc.vec.Vec Std.U8
abbrev Row := String × Std.U8 × Std.U32

theorem push_vec {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · simp at h

/-- An address as a constant of 32 or 64 bits. -/
def number (wide : Bool) (address : Nat) : Constant :=
  if wide then .i64 (BitVec.ofNat 64 address).toInt else .i32 (BitVec.ofNat 32 address).toInt

/-- A global that starts with an address, which has to fit. -/
structure Holds (a : exports.Addresses) (address : Nat) (mutable : Bool) (g : Global) : Prop where
  type : g.1.val = a.pointer_type.val ||| (if mutable then 256 else 0)
  init : bytes g.2.val = expression [number a.memory64 address]
  small : a.memory64 = false → address < 2^32

theorem to_u32 {v : Std.U64} {r} (h : core.convert.num.TryFromU32U64.try_from v = ok r) :
    (∃ x : Std.U32, r = .Ok x ∧ x.val = v.val) ∨ r = .Err () := by
  obtain ⟨r',run,yes,no⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  cases same (h.symm.trans run)
  by_cases small : v.val ≤ Std.U32.max
  · exact .inl (yes small)
  · exact .inr (no (by omega))

theorem refused {T E F : Type} {conv : core.convert.From F E} {e : core.result.Result Never E} {r : core.result.Result T F}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T conv e = ok r) : ∃ f, r = .Err f := by
  cases e with
  | Ok n => cases n
  | Err e =>
    obtain ⟨f,_,h⟩ := bind_ok.mp h
    exact ⟨f,(same h).symm⟩

/-- `?` goes on only with a value. -/
syntax "ask " ident " as " rcasesPat " from " ident : tactic
macro_rules
  | `(tactic| ask $r as $v from $run) => `(tactic|
      (rcases $r:ident with $v:rcasesPat | _
       rotate_left
       focus
         exfalso
         obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
         cases same go
         first
           | (cases refused $run:ident with | _ _ is => cases is)
           | (obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
              obtain ⟨_,is⟩ := refused go
              cases is
              cases same $run:ident)
       obtain ⟨_,go,$run:ident⟩ := bind_ok.mp $run:ident
       cases same go))

private theorem signed_size {v : Int} (lo : -2^63 ≤ v) (hi : v < 2^63) : (CoreLink.putSigned v).size ≤ 10 := by
  rw [← LebPut.signed,bytes_size]
  exact (SignedLeb.shortest v 9).mpr (by constructor <;> omega)

private theorem address_size (q : _root_.bald_wasm_binary.binary.Pointer) : (expression [WasmBytes.address q]).size ≤ 12 := by
  have narrow (v : Int) : expression [.i32 v] = CoreLink.single 0x41 ++ CoreLink.putSigned v ++ CoreLink.single 0x0b := by
    simp [expression,WasmLink.Tables.constants]
    rfl
  have wide (v : Int) : expression [.i64 v] = CoreLink.single 0x42 ++ CoreLink.putSigned v ++ CoreLink.single 0x0b := by
    simp [expression,WasmLink.Tables.constants]
    rfl
  cases q with
  | Narrow n =>
    have b := (UScalar.hcast .I32 n).hBounds
    have := signed_size (v := (UScalar.hcast .I32 n).val) (by simp at b ⊢; omega) (by simp at b ⊢; omega)
    rw [WasmBytes.address,narrow]
    simp only [ByteArray.size_append,CoreLink.size_single]
    omega
  | Wide n =>
    have b := (UScalar.hcast .I64 n).hBounds
    have := signed_size (v := (UScalar.hcast .I64 n).val) (by simp at b ⊢; omega) (by simp at b ⊢; omega)
    rw [WasmBytes.address,wide]
    simp only [ByteArray.size_append,CoreLink.size_single]
    omega

theorem pointer_exact {address : Std.U64} {wide : Bool} {p : bald_wasm_image_sections.bald_wasm_binary.binary.Pointer}
    (run : bald_wasm_image_sections.bald_wasm_binary.binary.Pointer.checked address wide = ok (.Ok p)) :
    (wide = false → address.val < 2^32) ∧
      ∀ init, bald_wasm_image_sections.bald_wasm_binary.binary.Pointer.expression p (.new Std.U8) = ok init →
      bytes init.val = expression [number wide address.val] := by
  have wrote (q : _root_.bald_wasm_binary.binary.Pointer) (init) (h : q.expression (.new Std.U8) = ok init) :
      bytes init.val = expression [WasmBytes.address q] := by
    obtain ⟨w,go,e⟩ := WasmBytes.expression_put (.new Std.U8) q (by
      have := address_size q
      simp
      scalar_tac)
    cases same (h.symm.trans go)
    simpa using e
  unfold bald_wasm_image_sections.bald_wasm_binary.binary.Pointer.checked at run
  cases wide with
  | true =>
    cases same run
    refine ⟨by simp,fun init h => ?_⟩
    rw [wrote (.Wide address) init h]
    simp only [WasmBytes.address,number,ite_true]
    congr 3
    simp [BitVec.toInt_eq_toNat_bmod]
  | false =>
    obtain ⟨r,conv,run⟩ := bind_ok.mp run
    ask r as x from run
    cases same run
    rcases to_u32 conv with ⟨_,e,value⟩ | e <;> cases e
    refine ⟨fun _ => by scalar_tac,fun init h => ?_⟩
    rw [wrote (.Narrow x) init h]
    simp [WasmBytes.address,number,value]

theorem push_exact {a : exports.Addresses} {globals globals' : alloc.vec.Vec Global} {address : Std.U64} {mutable : Bool}
    (run : exports.Addresses.push a globals address mutable = ok (.Ok (),globals')) :
    ∃ g, globals'.val = globals.val ++ [g] ∧ Holds a address.val mutable g := by
  unfold exports.Addresses.push at run
  obtain ⟨r,made,run⟩ := bind_ok.mp run
  ask r as p from run
  obtain ⟨small,init⟩ := pointer_exact made
  obtain ⟨i,wrote,run⟩ := bind_ok.mp run
  obtain ⟨t,ht,run⟩ := bind_ok.mp run
  obtain ⟨u,hu,run⟩ := bind_ok.mp run
  obtain ⟨v,hv,run⟩ := bind_ok.mp run
  obtain ⟨w,hw,run⟩ := bind_ok.mp run
  obtain ⟨g,pushed,run⟩ := bind_ok.mp run
  cases same run
  refine ⟨_,push_vec pushed,?_,init _ wrote,small⟩
  cases same ht
  cases same hu
  cases same hw
  have hv : v = ⟨(core.convert.num.FromU32Bool.from mutable).bv <<< 8⟩ := by
    first
      | exact (same ((Straight.shl _ _ (by decide)).symm.trans hv)).symm
      | exact ((Straight.shlU32 _ _ (by decide)).symm.trans (same hv)).symm
  subst hv
  have wide : (core.convert.num.FromU32U8.from a.pointer_type).val = a.pointer_type.val :=
    (BitVec.toNat_setWidth 32 a.pointer_type.bv).trans
      (Nat.mod_eq_of_lt (by have := a.pointer_type.bv.isLt; change a.pointer_type.bv.toNat < _; simp at this; omega))
  rw [UScalar.val_or,wide]
  cases mutable <;> rfl

/-- In either overflow mode. -/
theorem next_index {a : Std.U32} {n : Std.Usize} {z : Std.U32}
    (h : a + UScalar.cast .U32 n = ok z ∨ lift (Std.U32.wrapping_add a (UScalar.cast .U32 n)) = ok z) :
    z.val = (a.val+n.val)%2^32 := by
  have cut : (UScalar.cast .U32 n : Std.U32).val = n.val%2^32 := by rw [UScalar.cast_val_eq]; rfl
  rcases h with h | h
  · have := plus h
    rw [cut] at this
    have := z.hBounds
    simp at this
    omega
  · rw [← same h,Std.U32.wrapping_add_val_eq,cut]
    simp [UScalar.size_def]

theorem constant_exact {a : exports.Addresses} {globals globals' : alloc.vec.Vec Global} {address : Std.U64} {id : Std.U32}
    (run : exports.Addresses.constant a globals address = ok (.Ok id,globals')) :
    id.val = (a.imported.val+globals.val.length)%2^32 ∧ ∃ g, globals'.val = globals.val ++ [g] ∧ Holds a address.val false g := by
  unfold exports.Addresses.constant at run
  obtain ⟨i,cast,run⟩ := bind_ok.mp run
  cases same cast
  obtain ⟨n,sum,run⟩ := bind_ok.mp run
  have sum := next_index (by first | exact .inl sum | exact .inr sum)
  obtain ⟨⟨r,w⟩,pushed,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  cases same run
  exact ⟨sum,push_exact pushed⟩

/-- The kind and index that an export gets, and the globals that are added for it. -/
inductive Shows (a : exports.Addresses) (globals : List Global) (s : exports.Exported) : Nat → Nat → List Global → Prop
  | func : s.kind.val = 0 → s.value.val < 2^32 → Shows a globals s 0 ((s.wrapper.map (·.val)).getD s.value.val) []
  | data {g} : s.kind.val = 1 →
      Holds a (if s.tls then (s.value.val+(2^64-a.tls_base.val))%2^64 else s.value.val) false g →
      Shows a globals s 3 ((a.imported.val+globals.length)%2^32) [g]
  | global : s.kind.val = 2 → s.value.val < 2^32 → Shows a globals s 3 s.value.val []
  | tag : s.kind.val = 4 → s.value.val < 2^32 → Shows a globals s 4 s.value.val []
  | table : s.kind.val = 5 → s.value.val < 2^32 → Shows a globals s 1 s.value.val []

theorem symbol_exact {label : String} {s : exports.Exported} {a : exports.Addresses} {globals globals' : alloc.vec.Vec Global}
    {rows rows' : alloc.vec.Vec Row} (run : exports.symbol label s a globals rows = ok (.Ok (),globals',rows')) :
    ∃ kind index more, rows'.val = rows.val ++ [(label,kind,index)] ∧ globals'.val = globals.val ++ more ∧
      Shows a globals.val s kind.val index.val more := by
  unfold exports.symbol at run
  have small {x : Std.U32} (e : x.val = s.value.val) : s.value.val < 2^32 := by scalar_tac
  split at run
  · rename_i kind
    obtain ⟨r,conv,run⟩ := bind_ok.mp run
    ask r as x from run
    rcases to_u32 conv with ⟨_,e,value⟩ | e <;> cases e
    obtain ⟨i,pick,run⟩ := bind_ok.mp run
    obtain ⟨w,pushed,run⟩ := bind_ok.mp run
    cases same run
    refine ⟨_,_,[],push_vec pushed,by simp,?_⟩
    have := Shows.func (a := a) (globals := globals.val) (s := s) (by rw [kind]; rfl) (small value)
    cases h : s.wrapper <;> rw [h] at pick this <;> cases same pick <;> simpa [value] using this
  · rename_i kind
    obtain ⟨⟨b,v⟩,pick,run⟩ := bind_ok.mp run
    obtain ⟨⟨r,w⟩,made,run⟩ := bind_ok.mp run
    have : b = a ∧ v.val = if s.tls then (s.value.val+(2^64-a.tls_base.val))%2^64 else s.value.val := by
      cases tls : s.tls <;> rw [tls] at pick
      · cases same pick
        simp
      · obtain ⟨_,sub,pick⟩ := bind_ok.mp pick
        cases same sub
        cases same pick
        exact ⟨rfl,by simp [Std.U64.wrapping_sub_val_eq,UScalar.size_def]⟩
    obtain ⟨rfl,value⟩ := this
    cases r with
    | Err =>
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
    | Ok id =>
      obtain ⟨w,pushed,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨at_,g,more,holds⟩ := constant_exact made
      refine ⟨_,_,[g],push_vec pushed,more,?_⟩
      rw [at_]
      exact .data (by rw [kind]; rfl) (value ▸ holds)
  all_goals try
    rename_i kind
    obtain ⟨r,conv,run⟩ := bind_ok.mp run
    ask r as x from run
    rcases to_u32 conv with ⟨_,e,value⟩ | e <;> cases e
    obtain ⟨w,pushed,run⟩ := bind_ok.mp run
    cases same run
    refine ⟨_,_,[],push_vec pushed,by simp,?_⟩
    rw [value]
    first
      | exact .global (by rw [kind]; rfl) (small value)
      | exact .tag (by rw [kind]; rfl) (small value)
      | exact .table (by rw [kind]; rfl) (small value)
  iterate 3 obtain ⟨_,_,run⟩ := bind_ok.mp run
  cases same run

#print axioms constant_exact
#print axioms symbol_exact
end WasmExportRow
