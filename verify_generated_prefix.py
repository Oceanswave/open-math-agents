"""Replay the actual native schedule using GMP cross-products and ordinary two-by-two matrices."""
from hashlib import sha256
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory
from verify_rational_jumps import decode, lean_cell

root = Path(__file__).resolve().parent
target = 'oeis-a048820.R1.H3.R8.H1.R1.H1.R2.H2'
src = (root/'project-orbit-window'/(target+'.lean')).read_text()
digits = re.search(r'def schedule10000000:List ℕ:=\[([\d, ]+)\]', src)[1]
steps = [int(h) for h in digits.split(',')]
seed = re.search(r'def initialCell174 : Box:=⟨([^⟩]+)⟩', src)[1]
a,b,c,d,j,m = [decode(i) for i in seed.split(',')]
assert m == 1<<174 and sum(steps)+174 == 10_000_000
assert len(src.encode()) < 90_000 and 'blockPrefix schedule10000000 11432464=true' in src
driver = r"""
int main() {
    Cell s{174};
    std::cin >> std::hex >> s.a >> s.b >> s.c >> s.d >> s.j >> std::dec;
    unsigned long h;
    while (std::cin >> h) {
        mpz_class m = mpz_class(1) << h;
        mpz_class scale = mpz_class(1) << (s.n+h);
        mpz_class j = scale*s.a / s.b;
        if ((j >> h) != s.j || j*s.b >= scale*s.a || scale*s.c >= (j+1)*s.d) return 2;
        mpz_class low = j % m;
        auto bits = low.get_str(2);
        bits.insert(0,h-bits.size(),'0');
        auto mtx = product({s.a,s.c,s.b,s.d},word_matrix(bits));
        s={s.n+h,mtx.a,mtx.c,mtx.b,mtx.d,j};
    }
    mpz_class scale = mpz_class(1) << 11432464;
    mpz_class j = scale*s.a/s.b;
    if (s.n != 10000000 || s.b*s.c-s.a*s.d != 1 ||
        j*s.b >= scale*s.a || scale*s.c >= (j+1)*s.d) return 3;
    write_cell(s,"terminal");
    auto bits = j.get_str(2);
    bits.insert(0,11432464-bits.size(),'0');
    std::ofstream("bits") << bits;
}
"""
with TemporaryDirectory() as tmp:
    folder = Path(tmp)
    code = (root/'search_farey_jumps.cpp').read_text().split('int main(',1)[0] + driver
    (folder/'replay.cpp').write_text(code)
    run(['c++','-O3','-std=c++17','replay.cpp','-lgmpxx','-lgmp','-o','replay'],cwd=tmp,check=True)
    data = ' '.join(format(i,'x') for i in (a,b,c,d,j))+'\n'+' '.join(str(h) for h in steps)
    run(['./replay'],cwd=tmp,input=data,text=True,check=True)
    terminal = (folder/'terminal').read_text().splitlines()
    endpoint = lean_cell(root/'GapJump10000000.lean')
    assert int(terminal[0]) == 10_000_000
    assert tuple(int(v,16) for v in terminal[1:]) == endpoint[:-1]
    assert sha256((folder/'bits').read_bytes()).hexdigest() == '5075ce44aad0dcc90dae7dfa5eeb8778ba0738de27c1e4541ceca55e077bfa9e'
print(f'{len(steps)} integer jumps from row 174 to 10,000,000 reproduce both endpoints and 11,432,464 digits.')

