import MachoTrieWhole
import MachoTrieExport
import LoopRounds

/-! A small export trie with `_a` and `_ab`, for which the assumptions about tries hold. `_a` is in the image, and `_ab` is `_b` of the first library. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (Trie Holds holds_append holds_file file)
open MachoLink.Tables.Trie (names exportBytes)
open MachoOctets (octet octets)
open MachoTrieNodes MachoTrieSizes MachoTrieLayout MachoTrieWhole
open bald_macho_trie_node (Node Terminal)
namespace MachoTrieExample
set_option linter.unusedSimpArgs false

theorem big : 2^32-1 ≤ Std.Usize.max := by scalar_tac
def text (l : List Std.U8) (h : l.length ≤ 100) : Slice Std.U8 := .from l (by have := big; omega)

def inside : Terminal := ⟨0#u64,16384#u64,none⟩
def elsewhere : Terminal := ⟨8#u64,1#u64,some (text [95#u8,98#u8] (by decide))⟩
def a : Edge := (text [95#u8,97#u8] (by decide),1#usize)
def b : Edge := (text [98#u8] (by decide),2#usize)
def edges (l : List Edge) (h : l.length ≤ 100) : alloc.vec.Vec Edge := .from l (by have := big; omega)
def root : Node := ⟨none,edges [a] (by decide)⟩
def upper : Node := ⟨some inside,edges [b] (by decide)⟩
def lower : Node := ⟨some elsewhere,edges [] (by decide)⟩
def nodes : Slice Node := .from [root,upper,lower] (by have := big; simp; omega)
/-- The nodes below come first. -/
def order : Slice Std.Usize := .from [2#usize,1#usize] (by have := big; simp; omega)
def zeros : Slice Std.Usize := .from [0#usize,0#usize,0#usize] (by have := big; simp; omega)
theorem nodes_val : nodes.val = [root,upper,lower] := by simp [nodes]
theorem order_val : order.val = [2#usize,1#usize] := by simp [order]
theorem edges_val (l h) : (edges l h).val = l := by simp [edges]

/-- What the reference makes of the names. -/
def trie : Trie := .edge [95,97] (some (payload inside)) (.edge [98] (some (payload elsewhere)) .nil .nil) .nil

theorem below0 : below nodes.val 0 = [a] := by rw [nodes_val]; exact edges_val _ (by decide)
theorem below1 : below nodes.val 1 = [b] := by rw [nodes_val]; exact edges_val _ (by decide)
theorem below2 : below nodes.val 2 = [] := by rw [nodes_val]; exact edges_val _ (by decide)
theorem a_text : octets a.1.val = [95,97] := by simp [a,text]; exact ⟨rfl,rfl⟩
theorem b_text : octets b.1.val = [98] := by simp [b,text]; rfl

theorem ordered : Ordered nodes.val [] order.val := by
  rw [order_val]
  refine ⟨by simp [nodes_val],by simp,?_,by simp [nodes_val],by simp,?_,trivial⟩
  · change ∀ e ∈ below nodes.val 2, _; rw [below2]; simp
  · change ∀ e ∈ below nodes.val 1, _; rw [below1]; simp [b]

/-! ## The writers return when there is room -/

section
open bald_macho_trie_node

theorem update_runs {out : Slice Std.U8} {i : Std.Usize} (x : Std.U8) (h : i.val < out.val.length) : ∃ r, Slice.update out i x = ok r ∧ r.val.length = out.val.length := by
  obtain ⟨r,run,is⟩ := Straight.result (Slice.update_spec out i x h)
  exact ⟨r,run,by rw [is]; simp⟩

theorem uleb_runs {out : Slice Std.U8} {i : Std.Usize} {v : Std.U64} (small : v.val < 128) (h : i.val < out.val.length) :
    ∃ q r, put_uleb out i v = ok (q,r) ∧ q.val = i.val+1 ∧ r.val.length = out.val.length := by
  obtain ⟨r,h1,l⟩ := update_runs (UScalar.cast .U8 v) h
  obtain ⟨q,h2,h2',vq⟩ := Straight.plusSize i 1#usize (by have := out.property; change i.val+1 ≤ _; omega)
  have one : put_uleb_loop.body out i v = ok (.done (out,i,v)) := by
    unfold put_uleb_loop.body
    rw [ite_eq_right (by change ¬ 128 ≤ v.val; omega)]
  refine ⟨q,r,?_,vq,l⟩
  unfold put_uleb put_uleb_loop
  rw [LoopRounds.last (y := (out,i,v)) one]
  simp only [bind_ok,uncurry_apply_pair,lift,h1,h2,h2']

theorem wide_runs {out : Slice Std.U8} {i : Std.Usize} (v : Std.U64) (h : i.val+5 ≤ out.val.length) :
    ∃ q r, put_wide out i v = ok (q,r) ∧ q.val = i.val+5 ∧ r.val.length = out.val.length := by
  have room := out.property
  obtain ⟨i1,a1,b1,v1⟩ := Straight.plusSize i 1#usize (by change i.val+1 ≤ _; omega)
  obtain ⟨i2,a2,b2,v2⟩ := Straight.plusSize i 2#usize (by change i.val+2 ≤ _; omega)
  obtain ⟨i3,a3,b3,v3⟩ := Straight.plusSize i 3#usize (by change i.val+3 ≤ _; omega)
  obtain ⟨i4,a4,b4,v4⟩ := Straight.plusSize i 4#usize (by change i.val+4 ≤ _; omega)
  obtain ⟨i5,a5,b5,v5⟩ := Straight.plusSize i 5#usize (by change i.val+5 ≤ _; omega)
  replace v1 : i1.val = i.val+1 := v1
  replace v2 : i2.val = i.val+2 := v2
  replace v3 : i3.val = i.val+3 := v3
  replace v4 : i4.val = i.val+4 := v4
  have s1 := Straight.shr v 7#i32 (by decide)
  have s2 := Straight.shr v 14#i32 (by decide)
  have s3 := Straight.shr v 21#i32 (by decide)
  have s4 := Straight.shr v 28#i32 (by decide)
  obtain ⟨o1,u1,l1⟩ := update_runs (out := out) (i := i) (UScalar.cast .U8 v ||| 128#u8) (by omega)
  unfold put_wide
  simp only [lift,bind_ok,u1,s1,s2,s3,s4,a1,a2,a3,a4,a5,b1,b2,b3,b4,b5]
  obtain ⟨o2,u2,l2⟩ := update_runs (out := o1) (i := i1) (UScalar.cast .U8 (Std.U64.wrapping_shr v (IScalar.hcast .U32 7#i32)) ||| 128#u8) (by omega)
  obtain ⟨o3,u3,l3⟩ := update_runs (out := o2) (i := i2) (UScalar.cast .U8 (Std.U64.wrapping_shr v (IScalar.hcast .U32 14#i32)) ||| 128#u8) (by omega)
  obtain ⟨o4,u4,l4⟩ := update_runs (out := o3) (i := i3) (UScalar.cast .U8 (Std.U64.wrapping_shr v (IScalar.hcast .U32 21#i32)) ||| 128#u8) (by omega)
  obtain ⟨o5,u5,l5⟩ := update_runs (out := o4) (i := i4) (UScalar.cast .U8 (Std.U64.wrapping_shr v (IScalar.hcast .U32 28#i32))) (by omega)
  refine ⟨i5,o5,?_,v5,by omega⟩
  simp only [Straight.shrU64 v 7#i32 (by decide),Straight.shrU64 v 14#i32 (by decide),Straight.shrU64 v 21#i32 (by decide),Straight.shrU64 v 28#i32 (by decide)] at u2 u3 u4 u5 ⊢
  simp only [u2,u3,u4,u5,bind_ok]

theorem bytes_runs {out l : Slice Std.U8} {i : Std.Usize} (h : i.val+l.val.length ≤ out.val.length) :
    ∃ q r, bald_macho_trie_node.put_bytes out i l = ok (q,r) ∧ q.val = i.val+l.val.length ∧ r.val.length = out.val.length := by
  have len : (Slice.len l).val = l.val.length := by simp
  obtain ⟨q,a,b,v⟩ := Straight.plusSize i (Slice.len l) (by have := out.property; omega)
  obtain ⟨⟨s,back⟩,cut,_,size,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i,q⟩ out
    (by change i.val ≤ q.val; omega) (by change q.val ≤ out.val.length; omega))
  obtain ⟨t,copied,is⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s l (by rw [size]; change q.val-i.val = l.val.length; omega))
  refine ⟨q,back t,?_,by omega,by simp [put]⟩
  unfold bald_macho_trie_node.put_bytes
  simp only [lift,bind_ok,a,b,core.slice.index.Slice.index_mut,uncurry_apply_pair]
  erw [cut]
  simp only [bind_ok,uncurry_apply_pair,copied]

/-- One node below, with its position in five bytes. -/
theorem node_runs {out t : Slice Std.U8} {i : Std.Usize} {es : Slice Edge} {e : Edge} {ps : Slice Std.Usize} (one : es.val = [e]) (small : t.val.length < 128)
    (there : e.2.val < ps.val.length) (h : i.val+(t.val.length+e.1.val.length+8) ≤ out.val.length) : ∃ q r, bald_macho_trie_node.put_encoded out i t es ps true = ok (q,r) := by
  obtain ⟨label,at_⟩ := e
  simp only at there h
  obtain ⟨i1,o1,h1,v1,l1⟩ := uleb_runs (v := UScalar.cast .U64 (Slice.len t)) (out := out) (i := i) (by rw [wide64]; simpa using small) (by omega)
  obtain ⟨i2,o2,h2,v2,l2⟩ := bytes_runs (out := o1) (l := t) (i := i1) (by omega)
  obtain ⟨o3,h3,l3⟩ := update_runs (out := o2) (i := i2) (UScalar.cast .U8 (Slice.len es)) (by omega)
  obtain ⟨i3,h4,h4',v3⟩ := Straight.plusSize i2 1#usize (by have := out.property; change i2.val+1 ≤ _; omega)
  replace v3 : i3.val = i2.val+1 := v3
  obtain ⟨i4,o4,h5,v4,l4⟩ := bytes_runs (out := o3) (l := label) (i := i3) (by omega)
  obtain ⟨⟨x,back⟩,h6,_,put⟩ := Straight.result (Slice.index_mut_usize_spec o4 i4 (by change _ < o4.val.length; omega))
  obtain ⟨p,h7,_⟩ := spot_ok there
  obtain ⟨i5,h8,h8',v5⟩ := Straight.plusSize i4 1#usize (by have := out.property; change i4.val+1 ≤ _; omega)
  replace v5 : i5.val = i4.val+1 := v5
  have l5 : (back 0#u8).val.length = o4.val.length := by rw [put]; simp
  obtain ⟨q,r,h9,_,_⟩ := wide_runs (out := back 0#u8) (i := i5) (UScalar.cast .U64 p) (by omega)
  have n0 := (LoopRounds.item es 0 (label,at_) [] (by simp [one])).1
  have n1 := LoopRounds.noItem es 1 (by simp [one])
  refine ⟨q,r,?_⟩
  unfold bald_macho_trie_node.put_encoded bald_macho_trie_node.put_edges put_edges_loop
  simp only [lift,bind_ok,h1,h2,uncurry_apply_pair,h3,h4,h4',SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [LoopRounds.more (y := (⟨es,1⟩,r,q)) (by
      simp only [put_edges_loop.body,n0,bind_ok,uncurry_apply_pair,h5,h6,h7,ite_true,h8,h8',lift,h9]),
    LoopRounds.last (y := (q,r)) (by simp only [put_edges_loop.body,n1,bind_ok,uncurry_apply_pair])]

theorem append_runs {t : Slice Std.U8} {es : Slice Edge} {e : Edge} {ps : Slice Std.Usize} (one : es.val = [e]) (small : t.val.length < 100) (label : e.1.val.length < 100)
    (there : e.2.val < ps.val.length) : ∃ done r, append_node (alloc.vec.Vec.new Std.U8) t es ps true = ok (done,r) := by
  have room := big
  have count : (Slice.len es).val = 1 := by simp [one]
  have size : (Slice.len t).val = t.val.length := by simp
  obtain ⟨below,a1,b1,v1⟩ := Straight.timesSize 5#usize (Slice.len es) (by rw [count]; change 5*1 ≤ _; omega)
  replace v1 : below.val = 5 := by rw [v1,count]; rfl
  obtain ⟨n1,h1,w1⟩ := MachoTrieSizes.uleb_size (UScalar.cast .U64 (Slice.len t))
  have one_byte : n1.val = 1 := by rw [w1,wide64,size,MachoTrieWrite.uleb_small (by omega)]; rfl
  obtain ⟨i5,a2,b2,v2⟩ := Straight.plusSize n1 (Slice.len t) (by omega)
  obtain ⟨n2,h2,w2⟩ := MachoTrieSizes.labels_size (edges := es) (by rw [one]; simp; omega)
  replace w2 : n2.val = 1+(e.1.val.length+1) := by rw [w2,one]; simp
  obtain ⟨i7,a3,b3,v3⟩ := Straight.plusSize i5 n2 (by omega)
  obtain ⟨i8,a4,b4,v4⟩ := Straight.plusSize i7 below (by omega)
  have none_ : (alloc.vec.Vec.len (alloc.vec.Vec.new Std.U8)).val = 0 := by simp
  obtain ⟨i9,a5,b5,v5⟩ := Straight.plusSize (alloc.vec.Vec.len (alloc.vec.Vec.new Std.U8)) i8 (by omega)
  obtain ⟨o,h3,w3⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new Std.U8) i9 0#u8 rfl)
  have long : o.slice.val.length = i9.val := by change o.val.length = _; rw [w3]; simp [List.resize]
  obtain ⟨q,r,h4⟩ := node_runs (out := o.slice) (t := t) (i := alloc.vec.Vec.len (alloc.vec.Vec.new Std.U8)) one (by omega) there (by omega)
  unfold append_node
  rw [ite_eq_right (by change ¬ 255 < (Slice.len es).val; omega)]
  simp only [ite_true,lift,bind_ok,a1,b1,h1,a2,b2,h2,a3,b3,a4,b4,a5,b5,h3,alloc.vec.Vec.deref_mut,uncurry_apply_pair,h4]
  exact ⟨_,_,rfl⟩
end

/-! ## The examples -/

/-- **dyld finds both names** in the trie as it is laid out. -/
theorem found : ∃ stop ps, bald_macho_trie_node.lay_out nodes order zeros 10#usize = ok (stop,ps) ∧
    Trie.read (file (bytes true (leaf nodes.val 0) (placed ps.val (below nodes.val 0)) ++ order.val.flatMap fun i => nodeBytes nodes.val ps.val i.val)) =
      .ok [([95,97],file (payload inside)),([95,97,98],file (payload elsewhere))] := by
  have fits : 10+(order.val.map fun i => bound nodes.val i.val).sum ≤ 200 := by
    rw [order_val]; change 10+(bound nodes.val 2+(bound nodes.val 1+0)) ≤ 200
    unfold bound; rw [below1,below2,nodes_val]; decide +kernel
  obtain ⟨stop,ps,run,long,laid⟩ := lay_out (start := 10#usize) (ps := zeros) ordered (by simp [nodes_val,zeros]) (by have := big; change 10+_ ≤ _; omega)
  refine ⟨stop,ps,run,?_⟩
  rw [order_val] at laid
  obtain ⟨p2,p1,_⟩ := laid
  replace p2 : spot ps.val 2 = 10 := p2
  have l0 : leaf nodes.val 0 = none := by rw [nodes_val]; rfl
  have l1 : leaf nodes.val 1 = some (payload inside) := by rw [nodes_val]; rfl
  have l2 : leaf nodes.val 2 = some (payload elsewhere) := by rw [nodes_val]; rfl
  have n2 : nodeBytes nodes.val ps.val 2 = [5,8,1,95,98,0,0] := by
    unfold nodeBytes; rw [below2,l2,show placed ps.val [] = [] from rfl]; decide +kernel
  replace p1 : spot ps.val 1 = 17 := by
    have : spot ps.val 1 = 10+(nodeBytes nodes.val ps.val 2).length := p1
    rw [this,n2]; rfl
  have n1 : nodeBytes nodes.val ps.val 1 = [4,0,128,128,1,1,98,0,10] := by
    unfold nodeBytes; rw [below1,l1,show placed ps.val [b] = [([98],10)] by simp only [placed,List.map_cons,List.map_nil,b_text]; rw [show spot ps.val b.2.val = 10 from p2]]
    decide +kernel
  have n0 : bytes true (leaf nodes.val 0) (placed ps.val (below nodes.val 0)) = [0,1,95,97,0,145,128,128,128,0] := by
    rw [below0,l0,show placed ps.val [a] = [([95,97],17)] by simp only [placed,List.map_cons,List.map_nil,a_text]; rw [show spot ps.val a.2.val = 17 from p1]]
    decide +kernel
  have rest_ : (order.val.flatMap fun i => nodeBytes nodes.val ps.val i.val) = [5,8,1,95,98,0,0,4,0,128,128,1,1,98,0,10] := by
    rw [order_val]
    change nodeBytes nodes.val ps.val 2++(nodeBytes nodes.val ps.val 1++[]) = _
    rw [n2,n1]; rfl
  have all := holds_append.mp (holds_file (bytes true (leaf nodes.val 0) (placed ps.val (below nodes.val 0)) ++ order.val.flatMap fun i => nodeBytes nodes.val ps.val i.val))
  have fits (i : Nat) (h : i ≤ 2) : MachoTrieWhole.Fits nodes.val i := by
    unfold MachoTrieWhole.Fits
    match i, h with
    | 0, _ => rw [below0]; exact ⟨by decide,fun e m => by rw [List.mem_singleton] at m; subst m; rw [a_text]; decide⟩
    | 1, _ => rw [below1]; exact ⟨by decide,fun e m => by rw [List.mem_singleton] at m; subst m; rw [b_text]; decide⟩
    | 2, _ => rw [below2]; exact ⟨by decide,by simp⟩
  have size : (file (bytes true (leaf nodes.val 0) (placed ps.val (below nodes.val 0)) ++ order.val.flatMap fun i => nodeBytes nodes.val ps.val i.val)).size = 26 := by
    rw [n0,rest_]; rfl
  have read := trie_reads (nodes := nodes.val) (ps := ps.val) (order := order.val) (wide := true) (f := trie) (start := 10) (stop := stop.val) ordered
    (by rw [order_val]; exact ⟨p2,p1.trans (by rw [show (2#usize : Std.Usize).val = 2 from rfl,n2]; rfl),‹_›⟩)
    ⟨a_text.symm,l1.symm,by change Tree _ _ (below nodes.val 1); rw [below1]; exact ⟨b_text.symm,l2.symm,by change _ = _; exact below2,rfl⟩,rfl⟩
    (by rw [below0,order_val]; simp [a]) (by rw [order_val]; decide)
    ⟨fits 0 (by decide),fun i m => fits i.val (by rw [order_val] at m; simp at m; rcases m with rfl | rfl <;> decide)⟩
    (by rw [size]; decide) (fun _ => by rw [size]; decide) all.1 (by have := all.2; rw [n0] at this; rw [n0]; exact this)
  rw [read,l0]; rfl
#print axioms found

/-- **A node is appended** to an empty table. -/
theorem appended : ∃ r, bald_macho_trie_node.append_node (alloc.vec.Vec.new Std.U8) (text [1#u8,2#u8] (by decide)) root.edges.deref order true = ok (true,r) ∧
    octets r.val = bytes true (some [1,2]) [([95,97],1)] := by
  have one : root.edges.deref.val = [a] := by simp [alloc.vec.Vec.deref]; exact edges_val _ (by decide)
  obtain ⟨done,r,run⟩ := append_runs (t := text [1#u8,2#u8] (by decide)) (ps := order) one (by simp [text]) (by simp [a,text]) (by simp [a,order_val])
  have below : placed order.val [a] = [([95,97],1)] := by simp only [placed,List.map_cons,List.map_nil,a_text]; rw [order_val]; rfl
  have text_ : octets (text [1#u8,2#u8] (by decide)).val = [1,2] := by simp only [text,Slice.from_val]; rfl
  have long : (bytes true (some [1,2]) [([95,97],1)]).length = 12 := by decide +kernel
  have := MachoTrieExport.append_node (by rw [one]; simp [a,order_val]) (by rw [one,below,text_,long]; have := big; change 0+12 ≤ _; omega) run
  rw [one,below,text_] at this
  obtain ⟨rfl,is⟩ := this
  exact ⟨r,run,is⟩
#print axioms appended

/-- **The payloads are those of the reference**, for an address in the image and for a name of a library. -/
theorem exported : exportBytes 0x100000000 ⟨"_a",.regular 0x100004000,false⟩ = .ok (payload inside) ∧
    exportBytes 0x100000000 ⟨"_ab",.reexport 0 "_b",false⟩ = .ok (payload elsewhere) := by
  constructor
  · exact MachoTrieExport.payload_exports (base := 0x100000000) (kind := 0) (weak := false) (t := inside) (here := "_a") (there := "")
      (by decide) (by decide) (fun _ => by decide) nofun
  · refine MachoTrieExport.payload_exports (base := 0x100000000) (kind := 0) (weak := false) (t := elsewhere) (here := "_ab") (there := "_b")
      (by decide) (by decide) nofun (fun l h => ⟨rfl,by decide,?_⟩)
    cases h
    simp only [text,Slice.from_val]
    unfold MachoLink.Tables.Trie.nameThere
    rw [ite_eq_right (by decide)]
    decide +kernel
#print axioms exported
end MachoTrieExample
