#!/usr/bin/env python3
"""Retain DLL RVA fixtures and compare linking with independent loader controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline', type=Path)
p.add_argument('candidate', type=Path)
p.add_argument('--work-dir', type=Path, required=True)
p.add_argument('--wine-prefix', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
env = dict(os.environ, WINEPREFIX=str(a.wine_prefix.resolve()), WINEDEBUG='-all', BALD_CACHE='0')
report = {'baseline_binary_sha256': hashlib.sha256(a.baseline.read_bytes()).hexdigest(), 'candidate_binary_sha256': {n: hashlib.sha256((a.candidate/n).read_bytes()).hexdigest() for n in ('bald','bald-pe')}, 'cases': []}

def run(argv):
    return subprocess.run(list(map(str,argv)), env=env, capture_output=True, check=True)

def u32(data, at):
    return struct.unpack_from('<I',data,at)[0]

def wine(image):
    r = subprocess.run(['wine',str(image)],env=env,cwd=image.parent,capture_output=True,timeout=60)
    assert r.returncode == 42, (image,r.returncode,r.stderr)
    return {'exit':r.returncode,'image_sha256':hashlib.sha256(image.read_bytes()).hexdigest()}

for arch,target,emulation,entry in [('x64','x86_64-pc-windows-msvc','i386pep','entry'),('i386','i686-pc-windows-msvc','i386pe','_entry')]:
    work = a.work_dir.resolve()/arch
    work.mkdir(parents=True,exist_ok=True)
    def cc(name,text):
        source=work/(name+'.c');source.write_text(text)
        obj=source.with_suffix('.obj')
        run(['clang','-target',target,'-O1','-c',source,'-o',obj])
        return obj
    provider=cc('provider','int a_func(void){return 35;} int z_value=7;')
    root=cc('root','int a_func(void); __declspec(dllimport) extern int z_value; int entry(void){return a_func()+z_value;}')
    dll=work/'provider.dll'
    run(['lld-link','/dll','/noentry','/nodefaultlib','/safeseh:no','/timestamp:0','/export:a_func','/export:z_value,DATA','/out:'+str(dll),'/implib:'+str(work/'provider.lib'),provider])
    def link(binary,image,library):
        return subprocess.run([str(binary),'--no-fork','--threads=1','-m',emulation,'-e',entry,'--subsystem','console','--disable-auto-import','--no-insert-timestamp',str(root),str(library),'-o',str(image)],env=env,capture_output=True)
    baseline_control=work/'baseline-control.exe'
    linked=link(a.baseline,baseline_control,dll)
    assert linked.returncode==0,linked.stderr
    llvm_control=work/'llvm-control.exe'
    run(['lld-link','/entry:entry','/subsystem:console','/nodefaultlib','/safeseh:no','/timestamp:0','/out:'+str(llvm_control),root,work/'provider.lib'])
    original=dll.read_bytes()
    pe=u32(original,0x3c);optional=pe+24
    count=struct.unpack_from('<H',original,pe+6)[0]
    sections=optional+struct.unpack_from('<H',original,pe+20)[0]
    directory=optional+(112 if arch=='x64' else 96)
    def offset(rva):
        for index in range(count):
            s=sections+index*40;address=u32(original,s+12);rawsize=u32(original,s+16)
            if address<=rva<address+rawsize:
                return u32(original,s+20)+rva-address
        raise ValueError(rva)
    export=offset(u32(original,directory))
    spare=(sections+count*40+15)&~15
    assert spare+40<=u32(original,optional+60)
    for variant in ['short-directory','header-directory','header-name','zero-virtual-size']:
        folder=work/variant;folder.mkdir(exist_ok=True)
        image=bytearray(original)
        if variant=='short-directory':struct.pack_into('<I',image,directory+4,40)
        elif variant=='header-directory':
            image[spare:spare+40]=image[export:export+40]
            struct.pack_into('<II',image,directory,spare,40)
        elif variant=='header-name':
            names=offset(u32(original,export+32));name=offset(u32(original,names))
            assert original[name:name+7]==b'a_func\0'
            image[spare:spare+7]=image[name:name+7]
            struct.pack_into('<I',image,names,spare)
        else:
            for index in range(count):struct.pack_into('<I',image,sections+index*40+8,0)
        struct.pack_into('<I',image,optional+64,0)
        variant_dll=folder/'provider.dll';variant_dll.write_bytes(image)
        row={'arch':arch,'variant':variant,'expected':42,'loader_controls':{},'candidate_runs':{},'dll_sha256':hashlib.sha256(image).hexdigest()}
        for label,control in [('baseline original-DLL link',baseline_control),('LLVM import-library link',llvm_control)]:
            exe=folder/control.name;shutil.copyfile(control,exe)
            row['loader_controls'][label]=wine(exe)
        failed=link(a.baseline,folder/'baseline.exe',variant_dll)
        row['baseline_link_exit']=failed.returncode
        row['baseline_link_stderr']=failed.stderr.decode(errors='replace')
        assert failed.returncode!=0, (arch,variant,'baseline unexpectedly accepted fixture')
        for binary in ('bald','bald-pe'):
            exe=folder/(binary+'.exe')
            linked=link(a.candidate/binary,exe,variant_dll)
            assert linked.returncode==0,linked.stderr
            row['candidate_runs'][binary]=wine(exe)
        report['cases'].append(row)
        a.output.write_text(json.dumps(report,indent=2)+'\n')
        print(arch,variant,'baseline refuses; both loader controls and both candidates return 42',flush=True)
