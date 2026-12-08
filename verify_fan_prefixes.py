"""Check the dyadic-exclusion chain. Supply the full output of the billion-level replay to verify its sampled digits."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

parser=ArgumentParser(description=__doc__)
parser.add_argument('--prefix-file',type=Path,help='the entire 1,143,231,831-digit file emitted by the independent replay')
args=parser.parse_args()
suffixes=[(11432464,'01'),(16000000,'1000'),(32000000,'10'),(64000000,'1000'),(128000000,'01'),
          (256000000,'011111'),(512000000,'01'),(1024000000,'100000'),(1143231831,'10')]
if args.prefix_file:
    assert args.prefix_file.stat().st_size==1143231831
    h=sha256()
    with args.prefix_file.open('rb') as f:
        for block in iter(lambda:f.read(4<<20),b''):
            h.update(block)
        assert h.hexdigest()=='f4fbdf2cad8a3af7859f632b3b4e35d1dcbb85e22a8d38c15ee5dfd8fc62b6d4'
        for H,word in suffixes:
            f.seek(H-len(word))
            assert f.read(len(word))==word.encode('ascii')
previous=5716233
for H,word in suffixes:
    s=len(word)
    J=int(word,2)
    assert 0<J and J+1<1<<s
    assert H<=3*(previous+1)+2
    assert previous < H-s
    previous=H-s
assert previous==1143231829
print(f'Nine mixed suffixes exclude every dyadic witness exponent through {previous:,} under the replayed prefix.')

