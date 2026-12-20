import DynEmit

open Relr.Dynamic.Emit

def main (args : List String) : IO Unit := do
  let some [got,tls,item,obj,igot,resolver,gotPlt,choose,plt,i,f,pre,n,init,m,fini,k] :=
      args.mapM String.toNat? | throw (IO.userError "invalid layout")
  let requests := [Request.tp got 0 tls 0, .copy item obj, .ifunc igot 0 resolver, .jump gotPlt 0 choose]
  let rows := (Mir.stores 0 requests).flatMap (·.bytes)
  let hooks : Hooks := ⟨some i,some f,some (pre,n),some (init,m),some (fini,k)⟩
  let slot := Relr.octets 8 (Mir.gotWord gotPlt plt 0 false).2
  IO.println (rows ++ slot ++ Mir.dynamic (Mir.hooks hooks))
