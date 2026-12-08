"""Recompute every accelerated Farey jump from its exact archived seed using GMP."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
import json
from verify_rational_jumps import lean_cell
root=Path(__file__).resolve().parent
def replay(start,target,digits,exponent):
    with TemporaryDirectory() as t:
        temp=Path(t);exe=temp/'jump';prefix=temp/'prefix'
        run(['c++','-O3','-std=c++17',root/'search_farey_jumps.cpp','-lgmpxx','-lgmp','-o',exe],check=True)
        run(['c++','-O2',root/'farey_prefix_length.cpp','-lgmpxx','-lgmp','-o',prefix],check=True)
        at=start
        while at<target:
            a,b,c,d,j,M=lean_cell(root/f'GapJump{at}.lean')
            assert M==1<<at
            seed=temp/'seed'
            seed.write_text(str(at)+'\n'+''.join(f'{v:x}\n' for v in (a,b,c,d,j)))
            end=min(target,at+at//10)
            out=check_output([exe,seed,str(end),temp/'result'],text=True)
            assert len(out.splitlines())==1 and int(out.split()[1])==end
            fields=(temp/'result-final.hex').read_text().splitlines()
            assert int(fields[0])==end
            a,b,c,d,j=map(lambda s:int(s,16),fields[1:])
            assert (a,b,c,d,j,1<<end)==lean_cell(root/f'GapJump{end}.lean')
            at=end
        assert (b+d).bit_length()-1==exponent
        n=int(check_output([prefix],text=True,input='\n'.join(f'{v:x}' for v in (a,b,c,d))+'\n'))
        assert n==digits
        print(f'{target:,} checked rows, {digits:,} common binary digits, rational denominator exponent {exponent:,}.')

