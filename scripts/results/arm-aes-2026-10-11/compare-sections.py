import hashlib, json, struct, sys
from pathlib import Path

def sections(path):
    data = Path(path).read_bytes()
    assert data[:6] == b'\x7fELF\x02\x01'
    offset = struct.unpack_from('<Q', data, 40)[0]
    size, count, names_index = struct.unpack_from('<HHH', data, 58)
    headers = [struct.unpack_from('<IIQQQQIIQQ', data, offset + i * size) for i in range(count)]
    header = headers[names_index]
    names = data[header[4]:header[4] + header[5]]
    return {names[h[0]:].split(b'\0', 1)[0].decode(): data[h[4]:h[4] + h[5]] for h in headers if h[1] != 8}

base, candidate = map(sections, sys.argv[1:])
result = {'binaries': {str(path): hashlib.sha256(Path(path).read_bytes()).hexdigest() for path in sys.argv[1:]}, 'sections': {}}
for name in ['.text', '.rodata', '.eh_frame', '.data.rel.ro']:
    a, b = base[name], candidate[name]
    differences = [i for i, (x, y) in enumerate(zip(a,b)) if x != y]
    result['sections'][name] = {'size_base': len(a), 'size_candidate': len(b), 'sha256_base': hashlib.sha256(a).hexdigest(), 'sha256_candidate': hashlib.sha256(b).hexdigest(), 'different_bytes': len(differences)}
    if name == '.data.rel.ro':
        offsets = sorted(set(i // 4 * 4 for i in differences))
        result['sections'][name]['changed_words'] = [{'offset': i, 'base': struct.unpack_from('<I',a,i)[0], 'candidate': struct.unpack_from('<I',b,i)[0]} for i in offsets]
print(json.dumps(result, indent=2))
