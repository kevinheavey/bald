import Control_bald_output_dyn_tables
import Control_bald_output_dyn_relocs
import Control_bald_output_dyn_records
import Control_bald_output_plt
import ElfExpr
import DynEmitMir

/-! Successful x86-64 RELA constructors. A path names the writes to read
in dependency order. Inputs are produced by layout, symbol resolution or
the enclosing iterator. Jump records include both sides of the call. -/
open Aeneas.Control.Data Control_bald_output_dyn_tables Control_bald_output_dyn_relocs
open Control_bald_output_dyn_records Control_bald_output_plt
open Relr.Dynamic.Emit Observe Observe.Math ElfExpr
namespace RelaFields

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

structure Sources where
  copy := data_fn_copyRel
  iplt := data_fn_iplt
  ifunc := data_fn_ifunc
  dynamic := data_fn_dynamic
  classic := data_fn_classic
  ibt := data_fn_ibt
  jump := data_fn_jump
  tls := data_fn_tls
  fast := data_fn_fast

def addresses (got plt : Nat) (ibt := false) : Env :=
  if ibt then [("(*_4).addr",got), ("(*_3).addr",plt)]
  else [("(*_8).addr",got), ("(*_7).addr",plt)]

def classicPath : Trace :=
  [(25,[104,108,107,109,106,110,105,111,103,113,117,116,118,115,119,114,120,112])]

def ibtPath : Trace :=
  [(24,[117,118,116,121,120,122,119,123,115,125,129,128,130,127,131,126,132,124])]

def jump (s : Sources) (got i sym plt : Nat) (ibt marked : Bool) : Option (List Nat) := do
  let (t,pc,dest,idx,path) := if ibt then
      (s.ibt,41,221,113,ibtPath ++
        (if marked then [(39,[219,218,220,216])] else [(40,[216])]) ++ [(41,[225,226])])
    else
      (s.classic,40,202,101,classicPath ++
        (if marked then [(38,[201,199])] else [(39,[199])]) ++ [(40,[206,207])])
  let e ← trace t ((reg idx,i) :: addresses got plt ibt) path
  let .call "bald_output_plt::{bald_output_plt::PltSymbols<'_0>}::jump_slot" [_,_,_,site,addend] ←
    at? t pc (reg dest) | none
  fields s.jump [("_4",← operand e site), ("_5",← operand e addend), ("_10",sym)]
    [(0,[6]), (2,[9,8,15]), (3,[14,7,17])] 3 0

def put (t : Table) (e : Env) (pc dest : Nat) : Option (Nat × Nat) := do
  let .call "bald_binary_read::endian::ByteOrder::put_at" [_,p,v] ← at? t pc (reg dest) | none
  return (← operand e p, ← operand e v)

def gotWord (s : Sources) (got plt i : Nat) (ibt : Bool) : Option (Nat × Nat) := do
  let e := ((if ibt then "(*_4).offset" else "(*_8).offset"),got) :: addresses got plt ibt
  if ibt then
    put s.ibt (← trace s.ibt (("_113",i) :: e)
      [(35,[208,212,211,213,210,214,209,207]), (36,[206]), (37,[205,215])]) 37 203
  else
    put s.classic (← trace s.classic (("_101",i) :: e)
      (classicPath ++ [(34,[189,193,192,194,191,195,190,188]), (35,[187]), (36,[186,197,198,196])])) 36 184

theorem slot (got plt i : Nat) (ibt : Bool) :
    gotWord {} got plt i ibt = some (Mir.gotWord got plt i ibt) := by
  cases ibt <;> rfl

def tlsBase (got slot : Nat) : Env := [("_3.got_addr",got), ("_39",slot)]
def start : Trace := [(43,[43,44,42])]
def tpoff : Trace := [(58,[62]), (59,[60])]
def moduleId : Trace := [(120,[147]), (121,[146])]

def descriptor (t : Table) (e : Env) (path : Trace) (pc : Nat) : Option (List Nat) := do
  let e ← trace t e (start ++ path)
  let some [sym,addend] := fieldArgs t pc "_235" "()<u64, i64>" | none
  fields t (("_235.0",← operand e sym) :: ("_235.1",← operand e addend) :: e)
    [(268,[233,234,258,260]), (273,[263]), (274,[261]), (275,[259,265])] 275 257

def read (s : Sources) : Request → Option (List Nat)
  | .copy site sym => fields s.copy [("_2.0",site), ("_2.1",sym)]
      [(0,[3,4,5,8,7,10]), (1,[9,6])] 1 0
  | .iplt got i resolver => fields s.iplt [("(*_29).addr",got), ("_55",i), ("_56",resolver)]
      [(17,[22]), (31,[59,62,61,63,64,60,65,58,67]), (32,[66,70,69])] 32 57
  | .ifunc got i resolver => fields s.ifunc [("(*_12).addr",got), ("_26",i), ("_27",resolver)]
      [(8,[16]), (17,[35,38,37,39,40,36,41,34,43]), (18,[42,46,45])] 18 33
  | .indirect got offset resolver => fields s.ifunc
      [("_3.got_addr",got), ("_72",offset), ("(*_3.iplt_resolvers)[copy _121]",resolver)]
      [(71,[110,111,112,109]), (74,[117]), (75,[113]), (77,[120,119])] 77 108
  | .relative site resolver => fields s.dynamic [("_269",site), ("_270",resolver)]
      [(180,[272]), (183,[277]), (184,[273]), (185,[279])] 185 271
  | .tpWord site a => fields s.dynamic [("_231",site), ("_232",a)]
      [(210,[234,236]), (211,[235,238])] 211 233
  | .jump got i sym => jump s got i sym 0 false false
  | .jumpMarked got i sym plt => jump s got i sym plt false true
  | .ibt got i sym => jump s got i sym 0 true false
  | .ibtMarked got i sym plt => jump s got i sym plt true true
  | .tp got offset sym a => fields s.tls (("_79",sym) :: ("_47",a) :: tlsBase got offset)
      (start ++ tpoff ++ [(62,[75]), (63,[78,77,81,76,82])]) 63 74
  | .tpLocal got offset v base a => fields s.tls
      (("_99",v) :: ("_3.tls_base",base) :: ("_47",a) :: tlsBase got offset)
      (start ++ tpoff ++ [(32,[31]), (81,[93,94]), (82,[103,98]), (83,[97,104,96]),
        (86,[105]), (87,[95])]) 88 92
  | .dtp got offset sym a => fields s.tls (("_136",sym) :: ("_111",a) :: tlsBase got offset)
      (start ++ [(217,[132]), (218,[135,134,139]), (219,[138,133,141])]) 219 131
  | .moduleId got offset sym => fields s.tls (("_164",sym) :: tlsBase got offset)
      (start ++ moduleId ++ [(123,[160]), (124,[163,162,166,161])]) 124 159
  | .moduleOff got offset sym => fields s.tls (("_184",sym) :: tlsBase got offset)
      (start ++ [(128,[177,178]), (129,[180,176]), (130,[183,182,187]), (131,[186,181])]) 131 175
  | .own got offset => fields s.tls (tlsBase got offset)
      (start ++ moduleId ++ [(164,[204,205])]) 164 203
  | .ld got offset => fields s.tls (tlsBase got offset)
      (start ++ [(188,[221,223]), (189,[222])]) 189 220
  | .desc got offset sym => descriptor s.tls (("_243",sym) :: tlsBase got offset)
      [(267,[242,241])] 267
  | .descLocal got offset v base => descriptor s.tls
      (("_247",v) :: ("_3.tls_base",base) :: tlsBase got offset)
      [(32,[31]), (264,[251,246]), (265,[245])] 265
  | .fast got offset sym => do
    let e ← trace s.tls [("_3.got_addr",got)] [(9,[23,24])]
    let some [base,kind] := fieldArgs s.tls 10 "_22" "()<u64, u32>" | none
    fields s.fast [("_7",← operand e base), ("_55",offset), ("_72",sym), ("_8",← operand e kind)]
      [(26,[66,67,68,65]), (28,[71]), (29,[70,77,76]), (30,[69])] 30 64

theorem constructors (r : Request) : read {} r = some (Mir.fields r) := by
  cases r <;> rfl

end RelaFields
