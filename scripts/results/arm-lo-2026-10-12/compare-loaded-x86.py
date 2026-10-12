"""Compare every loaded ELF section, including addresses and zero-fill sizes."""
import hashlib
import json
import struct
import sys
from pathlib import Path


def loaded(path):
    data = Path(path).read_bytes()
    assert data[:6] == b'\x7fELF\x02\x01'
    offset = struct.unpack_from('<Q', data, 40)[0]
    size, count, names_index = struct.unpack_from('<HHH', data, 58)
    headers = [struct.unpack_from('<IIQQQQIIQQ', data, offset + i * size)
               for i in range(count)]
    header = headers[names_index]
    names = data[header[4]:header[4] + header[5]]
    return {
        names[h[0]:].split(b'\0', 1)[0].decode(): {
            'type': h[1], 'flags': h[2], 'address': h[3], 'size': h[5],
            'sha256': hashlib.sha256(data[h[4]:h[4] + h[5]]).hexdigest()
                      if h[1] != 8 else None,
        } for h in headers if h[2] & 2
    }


base, candidate = map(loaded, sys.argv[1:])
assert base.keys() == candidate.keys()
changed = [name for name in base if base[name] != candidate[name]]
result = {
    'binaries': {str(p): hashlib.sha256(Path(p).read_bytes()).hexdigest()
                 for p in sys.argv[1:]},
    'loaded_sections': len(base), 'changed_sections': changed,
    'sections': {name: {'base': base[name], 'candidate': candidate[name]}
                 for name in base},
}
print(json.dumps(result, indent=2))
assert set(changed) <= {'.note.gnu.build-id', '.data.rel.ro'}, changed
assert all(base[n][k] == candidate[n][k] for n in base for k in ['type', 'flags', 'address', 'size'])
