"""Run the clean proofs of a whole catalog, and write the graph of what rests on what."""
import importlib.util,sys,os,subprocess
from pathlib import Path
tree=Path(sys.argv[1]); out=Path(sys.argv[2]); form=sys.argv[3]; out.mkdir(parents=True,exist_ok=True)
os.environ["AENEAS_GRAPH"]=str(out)
sys.path.insert(0,str(tree/"scripts"))
sp=importlib.util.spec_from_file_location("c",tree/"scripts/check-crates-aeneas.py"); c=importlib.util.module_from_spec(sp); sp.loader.exec_module(c)
old=c.Shared.__init__; made=[]
def init(self,*a,**k): old(self,*a,**k); made.append(self)
c.Shared.__init__=init
settle=c.Mode.settle
def slim(self,name,crate,rows,edited,cwd):
    try: return settle(self,name,crate,rows,edited,cwd)
    except ValueError as e:
        print(f"FAILED {name} {self.checks}: {str(e)[-600:]}",flush=True); return cwd,{},False
    finally:
        for f in cwd.glob("*.llbc"): f.unlink()
        if name not in self.shared.compiled:
            for f in [*cwd.glob("*.olean*"),*cwd.glob("*.ir*")]: f.unlink()
c.Mode.settle=slim
from concurrent.futures import Future
baseline=c.Mode.baseline
def one(self,*a,**k):
    # Only the build with overflow checks writes the graph.
    if self.checks: return baseline(self,*a,**k)
    f=Future(); f.set_result(None); return f
c.Mode.baseline=one
import atexit,tempfile
real=tempfile.TemporaryDirectory
class T(real):
    def __exit__(self,*a):
        try:
            for s in made:
                ms=[m.stem for m in s.modules.glob("*.olean") if m.stem not in("AeneasChain",)]
                if not ms: continue
                q=lambda xs:"".join(f' "{x}"' for x in xs)
                (s.modules/"G.lean").write_text("import AeneasChain\n"+"".join(f"import {m}\n" for m in ms)+f'#check_files{q(m+"!" for m in ms)} #unused #graph "{out}/shared-{form}.tsv"\n')
                found=c.tools(Path.home()/"aeneas")
                r=subprocess.run([found["lean"],"G.lean"],cwd=s.modules,env=dict(os.environ,LEAN_PATH=f"{s.modules}:{s.modules.parent/'reference'}:{found['libs']}"),capture_output=True,text=True)
                print("shared modules",len(ms),r.returncode,r.stdout[-800:],flush=True)
        finally: return super().__exit__(*a)
c.tempfile.TemporaryDirectory=T
sys.argv=["check","--clean-only"]+([] if form=="shared" else ["--format",form])+[str(Path.home()/"aeneas")]+sys.argv[4:]
c.main()
