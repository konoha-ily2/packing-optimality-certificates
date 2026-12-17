from hashlib import sha256
from pathlib import Path
root = Path(__file__).resolve().parent
n = 0
for line in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    expected, rel = line.split('  ', 1)
    file = root/rel
    if sha256(file.read_bytes()).hexdigest() != expected:
        raise SystemExit('SHA-256 mismatch: ' + rel)
    n += 1
print(f'{n} file hashes match.')
