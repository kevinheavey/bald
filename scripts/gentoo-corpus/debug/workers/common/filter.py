# Keep the pinned release system and VDB, with only the pilot tree subset.
import tarfile,sys
with tarfile.open(sys.argv[1],'r|',bufsize=1024*1024) as src, tarfile.open(fileobj=sys.stdout.buffer,mode='w|',bufsize=1024*1024) as dest:
 for item in src:
  path=item.name.removeprefix('./')
  if path=='var/db/repos/gentoo':break
  if path.startswith(('corpus/','dev/','root/','home/','run/','tmp/','var/cache/')):continue
  dest.addfile(item,src.extractfile(item) if item.isreg() else None)
