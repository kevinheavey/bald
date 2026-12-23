import WasmShorten
import WasmFieldRead

/-! Bald first fills every field with all of its bytes, then shortens the module.
The Lean linker writes the short numbers at once. Both give the same bytes. -/
open Aeneas Aeneas.Std Result bald_wasm_compress LinkBytes WasmLink
namespace WasmShorten

/-- `b` is `b0` from `p` on, with the number of each fixup in all the bytes of its field. -/
def Filled (b0 b : ByteArray) (value : Fixup → CoreLink.Result Int) : Nat → List Fixup → Prop
  | p, [] => b.extract p b.size = b0.extract p b0.size
  | p, fx :: rest => ∃ r v, rule fx.kind = some r ∧ value fx = .ok v ∧ r.fits false v = true ∧
      (fx.kind = 6 → 0 ≤ v ∧ v < 2^31) ∧ p ≤ fx.offset ∧ fx.offset + r.field.width ≤ b.size ∧
      b.extract p fx.offset = b0.extract p fx.offset ∧
      b.extract fx.offset (fx.offset + r.field.width) = ⟨(r.field.encode v).toArray⟩ ∧
      Filled b0 b value (fx.offset + r.field.width) rest

/-- The number that `read_leb` found, as `rewrite` keeps it. -/
def number : bald_wasm_reloc_field.Number → compress.Encoding
  | .Unsigned v => .Number (.Unsigned v)
  | .Signed v => .Number (.Signed v)

/-- The edits hold what `read_leb` finds in the LEB128 fields. -/
inductive Reads (b : Slice Std.U8) : List Fixup → List Edit → Prop
  | nil : Reads b [] []
  | fixed {fx r rest l} : rule fx.kind = some r → r.field.leb = false → Reads b rest l → Reads b (fx :: rest) l
  | leb {fx r rest l} {kind : Std.U8} {field : Slice Std.U8} {s e : Std.Usize} {m} : rule fx.kind = some r →
      r.field.leb = true → kind.val = fx.kind → s.val = fx.offset → e.val = fx.offset + r.field.width →
      field.val = b.val.slice s.val e.val → bald_wasm_reloc_field.read_leb kind field = ok (some m) →
      Reads b rest l → Reads b (fx :: rest) ((s,e,number m) :: l)

private theorem joined (b : ByteArray) (i j k : Nat) (h : i ≤ j) (h' : j ≤ k) :
    b.extract i j ++ b.extract j k = b.extract i k := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left h,Nat.max_eq_right h']

private theorem same_bytes (l : List Std.U8) : bytes l = ⟨(WasmField.bytes l).toArray⟩ := by
  apply ByteArray.ext
  simp only [bytes,List.data_toByteArray]
  refine congrArg List.toArray (List.map_congr_left fun b _ => ?_)
  apply UInt8.toNat_inj.mp
  simp [raw]

private theorem fill_cons {fx : Fixup} {r : Rule} {v : Int} {value : Fixup → CoreLink.Result Int} (short : Bool) (b : ByteArray)
    (rest : List Fixup) (p : Nat) (out : ByteArray) (known : rule fx.kind = some r) (val : value fx = .ok v)
    (fits : r.fits false v = true) :
    fillFrom short b value (fx :: rest) p out =
      fillFrom short b value rest (fx.offset + r.field.width) (out ++ b.extract p fx.offset ++ r.encode short v) := by
  rw [fillFrom,known]
  simp only [val]
  change (CoreLink.require (r.fits false v) _ >>= fun _ => _) = _
  rw [fits]
  rfl

private theorem fill (b0 : ByteArray) (b : Slice Std.U8) (value : Fixup → CoreLink.Result Int) {fs : List Fixup}
    {l : List Edit} (reads : Reads b fs l) (q p : Nat) (out : ByteArray) (le : q ≤ p) (inside : p ≤ b.val.length)
    (filled : Filled b0 (bytes b.val) value p fs) :
    Ordered b.val.length q l ∧
      fillFrom true b0 value fs p (out ++ (bytes b.val).extract q p) = .ok (replaced (bytes b.val) q l out) := by
  have size : (bytes b.val).size = b.val.length := bytes_size _
  induction reads generalizing q p out with
  | nil =>
    refine ⟨trivial,?_⟩
    simp only [Filled] at filled
    simp only [fillFrom,replaced,pure,Except.pure]
    rw [← filled,ByteArray.append_assoc,joined _ _ _ _ le (by omega)]
  | @fixed fx r rest l known leb _ ih =>
    obtain ⟨r',v,known',val,fits,-,at_,room,before,here,after⟩ := filled
    cases known.symm.trans known'
    obtain ⟨order,run⟩ := ih q _ out (by omega) (by omega) after
    refine ⟨order,?_⟩
    rw [fill_cons true b0 rest p _ known val fits]
    simp only [Rule.encode,leb,Bool.false_eq_true,and_false,ite_false]
    rw [← run,← before,← here,ByteArray.append_assoc,ByteArray.append_assoc,joined _ _ _ _ at_ (by omega),
      joined _ _ _ _ le (by omega)]
  | @leb fx r rest l kind field s e m known leb same start stop cut read _ ih =>
    obtain ⟨r',v,known',val,fits,small,at_,room,before,here,after⟩ := filled
    cases known.symm.trans known'
    obtain ⟨m',read',short⟩ := WasmField.read_leb_short (kind := kind) (out := field) v (by rw [same]; exact known) leb
      (by rw [same]; exact small) (by
        rw [← stop,← start,← extract,← cut,same_bytes] at here
        simpa using here)
    rw [read] at read'
    have eq : m = m' := by simpa using read'
    subst eq
    have code_eq : code (number m) = r.short v := by rw [← short]; cases m <;> rfl
    obtain ⟨order,run⟩ := ih e.val e.val (out ++ (bytes b.val).extract q s.val ++ code (number m)) (Nat.le_refl _)
      (by omega) (by rw [stop]; exact after)
    refine ⟨⟨⟨by omega,by omega,by omega⟩,order⟩,?_⟩
    rw [fill_cons true b0 rest p _ known val fits]
    simp only [Rule.encode,leb,and_self,ite_true]
    rw [replaced,← run,code_eq,stop,start,ByteArray.extract_same,ByteArray.append_empty,← before,ByteArray.append_assoc (a := out),
      joined _ _ _ _ le at_]

/-- The module that `rewrite` returns is the one that the Lean linker writes with short numbers. -/
theorem rewrite_fill (b0 : ByteArray) (b : Slice Std.U8) (value : Fixup → CoreLink.Result Int) (fs : List Fixup)
    (l : List Edit) (it : alloc.vec.into_iter.IntoIter Edit) (out : Buffer) (removed : alloc.vec.Vec (Std.Usize × Std.I64))
    (here : it.val = l) (filled : Filled b0 (bytes b.val) value 0 fs) (reads : Reads b fs l) (fresh : out.val = [])
    (room : b.val.length + growth l ≤ Std.Usize.max) (room64 : b.val.length + growth l < 2^63)
    (rows : removed.val.length + l.length ≤ Std.Usize.max) :
    ∃ (out' : Buffer) (removed' : alloc.vec.Vec (Std.Usize × Std.I64)) (q : Std.Usize),
      compress.rewrite_loop0_loop0 it b out removed 0#usize = ok (out',removed',q,none) ∧ q.val ≤ b.val.length ∧
      fillFields true b0 fs.toArray value = .ok (bytes out'.val ++ (bytes b.val).extract q.val b.val.length) := by
  obtain ⟨order,run⟩ := fill b0 b value reads 0 0 ByteArray.empty (Nat.le_refl _) (Nat.zero_le _) filled
  obtain ⟨o,r,q,loop,last,all,-⟩ := shorten_ok b l it out removed 0#usize here (by simp) (by simpa using order)
    (by simp [fresh]; omega) (by simp [fresh]; omega) (by omega) rows
  refine ⟨o,r,q,loop,last,?_⟩
  rw [all,fresh]
  rw [ByteArray.extract_same,ByteArray.append_empty] at run
  exact run

/-- The Lean linker's own padded module is such a `b`. -/
theorem filled (b0 : ByteArray) (value : Fixup → CoreLink.Result Int) (fs : List Fixup) (p : Nat) (out b : ByteArray)
    (size : out.size = p)
    (good : List.Pairwise (fun a c : Fixup => ∀ r, rule a.kind = some r → a.offset + r.field.width ≤ c.offset) fs)
    (first : ∀ fx ∈ fs, p ≤ fx.offset) (inside : ∀ fx ∈ fs, ∀ r, rule fx.kind = some r → fx.offset + r.field.width ≤ b0.size)
    (small : ∀ fx ∈ fs, ∀ v, value fx = .ok v → fx.kind = 6 → 0 ≤ v ∧ v < 2^31)
    (run : fillFrom false b0 value fs p out = .ok b) : b.extract 0 p = out ∧ Filled b0 b value p fs := by
  induction fs generalizing p out with
  | nil =>
    have eq : out ++ b0.extract p b0.size = b := by injection run
    subst eq
    have start : (out ++ b0.extract p b0.size).extract 0 p = out := by
      rw [← size]; exact ByteArray.extract_append_eq_left rfl
    refine ⟨start,?_⟩
    simp only [Filled]
    exact ByteArray.extract_append_eq_right size.symm ByteArray.size_append
  | cons fx rest ih =>
    obtain ⟨next,good⟩ := List.pairwise_cons.mp good
    have le := first fx (by simp)
    have run0 := run
    rw [fillFrom] at run0
    cases known : rule fx.kind with
    | none => rw [known] at run0; cases run0
    | some r =>
    rw [known] at run0
    cases val : value fx with
    | error e => simp only [val] at run0; cases run0
    | ok v =>
    have fits : r.fits false v = true := by
      by_contra no
      simp only [val] at run0
      change (CoreLink.require (r.fits false v) _ >>= fun _ => _) = _ at run0
      rw [Bool.eq_false_iff.mpr no] at run0
      cases run0
    rw [fill_cons false b0 rest p out known val fits] at run
    have wide : r.encode false v = ⟨(r.field.encode v).toArray⟩ := by simp [Rule.encode]
    rw [wide] at run
    have fit := inside fx (by simp) r known
    have len : (⟨(r.field.encode v).toArray⟩ : ByteArray).size = r.field.width := by
      simp [ByteArray.size,encode_length]
    have gap : (b0.extract p fx.offset).size = fx.offset - p := by rw [ByteArray.size_extract]; omega
    obtain ⟨pre,after⟩ := ih (fx.offset + r.field.width) _ (by simp only [ByteArray.size_append,len,gap]; omega) good
      (fun c m => next c m r known) (fun c m => inside c (by simp [m])) (fun c m => small c (by simp [m])) run
    have long : fx.offset + r.field.width ≤ b.size := by
      have := congrArg ByteArray.size pre
      simp only [ByteArray.size_append,ByteArray.size_extract,len] at this
      omega
    have part (i j : Nat) (h : j ≤ fx.offset + r.field.width) : b.extract i j =
        (out ++ b0.extract p fx.offset ++ ⟨(r.field.encode v).toArray⟩).extract i j := by
      rw [← pre,ByteArray.extract_extract]
      congr 1 <;> omega
    have left : (out ++ b0.extract p fx.offset).size = fx.offset := by rw [ByteArray.size_append,gap]; omega
    refine ⟨?_,r,v,known,val,fits,small fx (by simp) v val,le,long,?_,?_,after⟩
    · rw [part 0 p (by omega),ByteArray.append_assoc]
      exact ByteArray.extract_append_eq_left size.symm
    · have pre' : b.extract 0 fx.offset = out ++ b0.extract p fx.offset := by
        rw [part _ _ (by omega)]
        exact ByteArray.extract_append_eq_left left.symm
      have cut : b.extract p fx.offset = (b.extract 0 fx.offset).extract p fx.offset := by
        rw [ByteArray.extract_extract]
        congr 1 <;> omega
      rw [cut,pre']
      exact ByteArray.extract_append_eq_right size.symm (by rw [← ByteArray.size_append,left])
    · rw [part _ _ (Nat.le_refl _)]
      exact ByteArray.extract_append_eq_right left.symm (by rw [left,len])

#print axioms rewrite_fill
#print axioms filled

end WasmShorten
